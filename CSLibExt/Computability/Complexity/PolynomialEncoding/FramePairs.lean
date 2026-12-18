/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import MathlibExt.Computability.TuringMachine.Iteration

/-!
# Checks on every pair of frames of a raw bit string

A raw bit string `delimit p₁ ++ ⋯ ++ delimit pₖ` lists the payloads `p₁, …, pₖ`, as the canonical
encoding of lists does. `pairsF P c xs` checks `P c pᵢ pⱼ` for every two positions `i < j` of the
payloads of `xs`, for instance that no two entries of a list are equal. It is the bounded
iteration of a step that checks the first payload against all later ones with
`Cslib.Complexity.PolynomialEncoding.FrameLoop.allF` and then drops it, so it is polynomial-time
whenever `P` is (`polyPairsF`).

* `pairsB R l` checks `R a b` for every two entries `a` before `b` of a list `l`;
  `pairsB_eq_true` reads it as `List.Pairwise`.
* `pairsF P c xs` is `pairsB (P c)` on the payloads of `xs`, and is `false` when `xs` is not a
  sequence of complete frames; `pairsF_decode` reads it on a decoded list.
* `polyPairsF`: the check is polynomial-time.
-/

@[expose] public section

namespace Cslib.Complexity.PolynomialEncoding.FramePairs

open MetaMathlibExt ComplexityTheory BitstringEncoding Computability
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

/-- **Check on every pair of entries of a list.** Let $R$ be a map from pairs of elements of a type
$X$ to Booleans. For a list $l = (x_1, \dots, x_k)$ of elements of $X$, $\mathrm{pairs}_R(l)$ is
$\mathrm{true}$ exactly when $R(x_i, x_j) = \mathrm{true}$ for all positions $1 \le i < j \le k$.

Source: derived here. -/
def pairsB {X : Type} (R : X → X → Bool) : List X → Bool
  | [] => true
  | x :: xs => xs.all (R x) && pairsB R xs

/-- **The check on every pair of entries is `List.Pairwise`.** For a map $R$ from pairs of elements
of a type $X$ to Booleans and a list $l = (x_1, \dots, x_k)$ of elements of $X$,
$\mathrm{pairs}_R(l) = \mathrm{true}$ if and only if $R(x_i, x_j) = \mathrm{true}$ for all
positions $1 \le i < j \le k$.

Source: derived here. -/
theorem pairsB_eq_true {X : Type} (R : X → X → Bool) (l : List X) :
    pairsB R l = true ↔ l.Pairwise fun a b => R a b = true := by
  induction l with
  | nil => simp [pairsB]
  | cons x xs ih => simp [pairsB, ih]

/-- **Check on every pair of frames.** Write $uv$ for the concatenation of bit strings $u$ and $v$,
and $\delta(p) = (\mathrm{true}, p_1, \dots, \mathrm{true}, p_n, \mathrm{false})$ for the
self-delimiting form of a bit string $p = (p_1, \dots, p_n)$. Let $P$ be a map from triples of bit
strings to Booleans, and let $c$ and $x$ be bit strings. Then $\mathrm{pairsF}_P(c, x)$ is
$\mathrm{true}$ exactly when $x = \delta(x_1) \cdots \delta(x_k)$ for some $k \ge 0$ and bit
strings $x_1, \dots, x_k$ with $P(c, x_i, x_j) = \mathrm{true}$ for all $1 \le i < j \le k$;
otherwise it is $\mathrm{false}$. In particular, it is $\mathrm{true}$ when $x$ is empty or
consists of one frame, and $\mathrm{false}$ when $x$ is not a concatenation of self-delimiting
forms.

Source: derived here. -/
def pairsF (P : List Bool → List Bool → List Bool → Bool) (c xs : List Bool) : Bool :=
  match undelimitBlocks xs with
  | some bs => pairsB (P c) bs
  | none => false

/-- **The check on every pair of frames of a framed list.** Write $\delta(p)$ for the
self-delimiting form of a bit string $p$. For a map $P$ from triples of bit strings to Booleans and
bit strings $c, x_1, \dots, x_k$, $\mathrm{pairsF}_P(c, \delta(x_1) \cdots \delta(x_k))$ is
$\mathrm{true}$ exactly when $P(c, x_i, x_j) = \mathrm{true}$ for all $1 \le i < j \le k$.

Source: derived here. -/
theorem pairsF_frames (P : List Bool → List Bool → List Bool → Bool) (c : List Bool)
    (bs : List (List Bool)) : pairsF P c (bs.map delimit).flatten = pairsB (P c) bs := by
  simp [pairsF, undelimitBlocks_flatten_delimit]

/-! ### The loop -/

-- The loop state `delimit [v] ++ delimit c ++ xs`: the verdict so far, the context and the frames
-- still to read.
private def stP (v : Bool) (c xs : List Bool) : List Bool :=
  delimit [v] ++ (delimit c ++ xs)

-- The check of one frame `x` against a later frame `y`, read on `delimit (delimit c ++ x) ++ y`.
private def rowP (P : List Bool → List Bool → List Bool → Bool) (cx y : List Bool) : Bool :=
  P (firstFrame cx) (afterFrame cx) y

-- One step checks the first frame against every later frame and drops it.
private def stepP (P : List Bool → List Bool → List Bool → Bool) (s : List Bool) : List Bool :=
  let v := (firstFrame s).headD false
  let c := firstFrame (afterFrame s)
  let xs := afterFrame (afterFrame s)
  stP (v && (xs.isEmpty || ((undelimit xs).isSome &&
    allF (rowP P) (delimit c ++ firstFrame xs) (afterFrame xs)))) c (afterFrame xs)

private theorem stepP_st (P : List Bool → List Bool → List Bool → Bool) (v : Bool)
    (c xs : List Bool) :
    stepP P (stP v c xs) =
      stP (v && (xs.isEmpty || ((undelimit xs).isSome &&
        allF (rowP P) (delimit c ++ firstFrame xs) (afterFrame xs)))) c (afterFrame xs) := by
  simp [stepP, stP]

private theorem allF_rowP (P : List Bool → List Bool → List Bool → Bool) (c x : List Bool)
    (bs : List (List Bool)) :
    allF (rowP P) (delimit c ++ x) (bs.map delimit).flatten = bs.all (P c x) := by
  unfold rowP
  simp [allF, undelimitBlocks_flatten_delimit]

private theorem delimit_append_isEmpty (b r : List Bool) : (delimit b ++ r).isEmpty = false := by
  cases b <;> simp [delimit]

private theorem stepP_iterate (P : List Bool → List Bool → List Bool → Bool) (c : List Bool) :
    ∀ (k : ℕ) (bs : List (List Bool)) (v : Bool), bs.length ≤ k →
      (stepP P)^[k] (stP v c (bs.map delimit).flatten) = stP (v && pairsB (P c) bs) c [] := by
  intro k
  induction k with
  | zero =>
    intro bs v h
    have hb : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hb
    simp [pairsB]
  | succ k ih =>
    intro bs v h
    rw [Function.iterate_succ_apply]
    cases bs with
    | nil =>
      have hfix : stepP P (stP v c []) = stP v c [] := by simp [stepP_st]
      have e := ih [] v (by simp)
      simp only [List.map_nil, List.flatten_nil] at e ⊢
      rw [hfix, e]
    | cons b bs =>
      rw [stepP_st]
      simp only [List.map_cons, List.flatten_cons, delimit_append_isEmpty, undelimit_delimit,
        Option.isSome_some, firstFrame_delimit, afterFrame_delimit, allF_rowP, Bool.false_or,
        Bool.true_and]
      rw [ih bs _ (by simp at h; omega)]
      simp only [pairsB, Bool.and_assoc]

private theorem length_stepP (P : List Bool → List Bool → List Bool → Bool) (s : List Bool) :
    (stepP P s).length ≤ s.length + 4 := by
  have h₁ := length_frames s
  have h₂ := length_frames (afterFrame s)
  have h₃ := length_afterFrame_le (afterFrame (afterFrame s))
  simp only [stepP, stP, List.length_append, length_delimit, List.length_cons, List.length_nil]
  omega

private theorem polyStepP {P : List Bool → List Bool → List Bool → Bool}
    (hP : IsPolyTime fun s => P (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s))) :
    IsPolyTime (stepP P) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hc : IsPolyTime fun s => firstFrame (afterFrame s) := hA.comp hF
  have hxs : IsPolyTime fun s => afterFrame (afterFrame s) := hA.comp hA
  have hv : IsPolyTime fun s => (firstFrame s).headD false := polyHead hF
  have hrow : IsPolyTime fun s => rowP P (firstFrame s) (afterFrame s) := by
    have := (polyPack (hF.comp hF) (polyPack (hF.comp hA) hA)).comp hP
    simpa only [Function.comp_def, firstFrame_delimit, afterFrame_delimit, rowP] using this
  have hall : IsPolyTime fun s =>
      allF (rowP P) (delimit (firstFrame (afterFrame s)) ++ firstFrame (afterFrame (afterFrame s)))
        (afterFrame (afterFrame (afterFrame s))) :=
    polyAllF hrow (polyPack hc (hxs.comp hF)) (hxs.comp hA)
  have hok := combine Bool.and hv (combine Bool.or (hxs.comp polyIsEmpty)
    (combine Bool.and (hxs.comp polyUndelimitIsSome) hall))
  exact polyPack (hok.comp isPolyTime_singleton) (polyPack hc (hxs.comp hA))

/-- **The check on every pair of frames is polynomial-time.** Write $uv$ for the concatenation of
bit strings $u$ and $v$, and
$\delta(p) = (\mathrm{true}, p_1, \dots, \mathrm{true}, p_n, \mathrm{false})$ for the
self-delimiting form of a bit string $p = (p_1, \dots, p_n)$. For a bit string $s$, let
$\mathrm{first}(s)$ be the payload of the first self-delimiting frame of $s$ and
$\mathrm{after}(s)$ the bit string after that frame, as in
`Cslib.Complexity.PolynomialEncoding.FrameLoop.firstFrame` and
`Cslib.Complexity.PolynomialEncoding.FrameLoop.afterFrame`. Let $P$ be a map from triples of bit
strings to Booleans, and let $\mathrm{pairsF}_P(c, x)$ be $\mathrm{true}$ exactly when
$x = \delta(x_1) \cdots \delta(x_k)$ for some $k \ge 0$ and bit strings $x_1, \dots, x_k$ with
$P(c, x_i, x_j) = \mathrm{true}$ for all $1 \le i < j \le k$, and $\mathrm{false}$ otherwise.
Suppose that the map that sends a bit string $s$ to
$P(\mathrm{first}(s), \mathrm{first}(s'), \mathrm{after}(s'))$, where $s' = \mathrm{after}(s)$, is
polynomial-time computable on all bit strings; on $s = \delta(c) \delta(x) y$ it takes the value
$P(c, x, y)$. If $C$ and $X$ are polynomial-time computable maps from bit strings to bit strings,
then the map $s \mapsto \mathrm{pairsF}_P(C(s), X(s))$ is polynomial-time computable.
Polynomial-time computability refers to the canonical bitstring encodings of bit strings and
Booleans.

Source: derived here. -/
theorem polyPairsF {P : List Bool → List Bool → List Bool → Bool}
    (hP : IsPolyTime fun s => P (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)))
    {c xs : List Bool → List Bool} (hc : IsPolyTime c) (hxs : IsPolyTime xs) :
    IsPolyTime fun s => pairsF P (c s) (xs s) := by
  let init (s : List Bool) := stP true (c s) (xs s)
  have hF := polyFirstFrame
  have hinit : IsPolyTime init := polyPack (polyConst [true]) (polyPack hc hxs)
  have hiter := IsPolyTime.iterate (polyStepP hP) 12 (fun t => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := length_stepP P t
    omega)
  have hloop := (hinit.comp hiter).comp (polyHead hF)
  have hframed := combine Bool.and (hxs.comp polyUndelimitBlocksIsSome) hloop
  convert hframed using 2 with s
  simp only [Function.comp_apply]
  cases hx : undelimitBlocks (xs s) with
  | none => simp [pairsF, hx]
  | some bs =>
    have ex := Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hx
    have hlen : bs.length ≤ (bitEncode (init s)).length + 1 := by
      have hb := Cslib.Complexity.PolynomialEncoding.blocks_length_le hx
      rw [length_bitEncode_bits]
      simp only [init, stP, List.length_append, length_delimit, List.length_cons,
        List.length_nil]
      omega
    have hi : init s = stP true (c s) (bs.map delimit).flatten := by
      simp only [init]
      rw [← ex]
    simp only [Option.isSome_some, Bool.true_and]
    rw [hi, stepP_iterate P _ _ bs true (by rw [← hi]; exact hlen), ex, pairsF_frames]
    simp [stP]

/-! ### The check on decoded lists -/

/-- **The check on every pair of frames reads a decoded list.** Let $\alpha$ be a type with a
canonical bitstring encoding, let $x$ be a bit string that decodes to a list
$(a_1, \dots, a_k)$ of elements of $\alpha$, let $c$ be a bit string, let $P$ be a map from triples
of bit strings to Booleans and $R$ a map from pairs of elements of $\alpha$ to Booleans such that
$P(c, y, z) = R(a, b)$ whenever the bit strings $y$ and $z$ decode to $a$ and $b$. Then
$\mathrm{pairsF}_P(c, x) = \mathrm{true}$ if and only if $R(a_i, a_j) = \mathrm{true}$ for all
$1 \le i < j \le k$, that is, $\mathrm{pairsF}_P(c, x) = \mathrm{pairs}_R(a_1, \dots, a_k)$.

Source: derived here. -/
theorem pairsF_decode {α : Type} [BitstringEncoding α]
    {P : List Bool → List Bool → List Bool → Bool} {R : α → α → Bool} {c x : List Bool}
    {as : List α} (h : bitDecode (α := List α) x = some as)
    (hPR : ∀ y z a b, bitDecode (α := α) y = some a → bitDecode (α := α) z = some b →
      P c y z = R a b) :
    pairsF P c x = pairsB R as := by
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some as at h
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
  have hf := List.mapM_eq_some_iff_forall₂.mp hm
  simp only [pairsF, hb]
  clear h hb hm
  induction hf with
  | nil => rfl
  | @cons y a ys as hya hrest ih =>
    simp only [pairsB, ih]
    congr 1
    clear ih
    induction hrest with
    | nil => rfl
    | cons hzb _ ih' => simp [hPR _ _ _ _ hya hzb, ih']

end Cslib.Complexity.PolynomialEncoding.FramePairs
