/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Complexity.Classes
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import MathlibExt.Computability.TuringMachine.Composition

/-!
# Collapse of the polynomial hierarchy to a level

For every $i \ge 1$, if $\Sigma^p_i = \Pi^p_i$ then $\mathsf{PH} = \Sigma^p_i$
(`ph_eq_SigmaK_of_SigmaK_eq_PiK`). The levels are those of `Cslib.Complexity.Classes`: a
language of level $k$ is given by a polynomial-time predicate and $k$ alternating quantifier
blocks over words of length at most a polynomial in the length of the input.

The proof has four steps.
- The complement of a language in $\Sigma^p_k$ is in $\Pi^p_k$, and conversely.
- A quantifier block in front that the predicate ignores gives $\Sigma^p_k \subseteq \Pi^p_{k+1}$
  and $\Pi^p_k \subseteq \Sigma^p_{k+1}$. So if $\Sigma^p_i = \Pi^p_i$, every level below $i$ is
  contained in $\Sigma^p_i$.
- A language in $\Sigma^p_{k+1}$ is a bounded existential quantifier over a language in
  $\Pi^p_k$ of encoded pairs $(x, w)$. Conversely, a bounded existential quantifier over a
  language in $\Sigma^p_{j+1}$ of encoded pairs stays in $\Sigma^p_{j+1}$: the two leading
  existential blocks merge into one, whose witness is the encoded pair of the two witnesses.
- So if $\Sigma^p_i = \Pi^p_i$, induction on $k \ge i$ gives $\Sigma^p_k \subseteq \Sigma^p_i$
  and $\Pi^p_k \subseteq \Pi^p_i$.

## Implementation notes

When quantifier blocks are combined, their length bounds differ: the bounds of a language of
encoded pairs depend on the length of the pair, hence on the first witness. The predicates built
here test the witness lengths themselves. The first witness longer than its bound makes an
existential block false and a universal block true, so quantifying up to any larger bound gives
the same language. The polynomial-time encoding helpers (`polySize`, `polyLengthLe`,
`polyDecode` and others) come from `CSLibExt.Complexity.KeyTheorems.PHCollapse`.

## References

Arora and Barak note the facts behind the first two steps, $\Pi^p_i = \mathbf{co}\Sigma^p_i$ and
$\Sigma^p_i \subseteq \Pi^p_{i+1}$, in Remark 5.5. They prove the case $\mathsf{P} = \mathsf{NP}$
of their Theorem 5.6 by removing the first quantifier, as in the third step, and say that the
case $\Sigma^p_i = \Pi^p_i$ is similar.

Source: S. Arora and B. Barak, _Computational Complexity: A Modern Approach_, Cambridge
University Press, 2009; numbering of the web draft of 2007-01-08 (the version read),
`https://theory.cs.princeton.edu/complexity/`: Section 5.2, Remark 5.5 and Theorem 5.6,
pp. 93–94.
-/

public section

namespace Cslib.PolynomialHierarchyCollapseWanted

open Cslib.Complexity.Classes
open MetaMathlibExt MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse
open Cslib.Complexity.PolynomialEncoding.StreamScan

/-! ### Reading raw encodings -/

-- The first field of an encoded pair, decoded.
private def fstW (s : Bits) : Bits := unframeBits (field true false s)

-- The second field of an encoded pair of bit strings, decoded.
private def sndW (s : Bits) : Bits := unframeBits (field false true s)

-- Drop the first `n` frames.
private def skipW : ℕ → Bits → Bits
  | 0, t => t
  | n + 1, t => skipW n (field false true t)

-- The witness at position `l` of an encoded pair of an input and a list of witnesses.
private def witW (l : ℕ) (s : Bits) : Bits := fstW (skipW l (field false true s))

-- The first `k` witnesses of an encoded list of witnesses.
private def readW : ℕ → Bits → List Bits
  | 0, _ => []
  | k + 1, t => fstW t :: readW k (field false true t)

private theorem encode_pair {β : Type} [BitstringEncoding β] (a : Bits) (b : β) :
    bitEncode (a, b) = delimit (bitEncode a) ++ bitEncode b := rfl

private theorem encode_cons (a : Bits) (l : List Bits) :
    bitEncode (a :: l) = delimit (bitEncode a) ++ bitEncode l := rfl

private theorem fstW_delimit (a r : Bits) : fstW (delimit (bitEncode a) ++ r) = a := by
  simp [fstW, field_delimit, unframeBits_encode]

private theorem tail_delimit (a r : Bits) : field false true (delimit a ++ r) = r := by
  simp [field_delimit]

private theorem fstW_pair {β : Type} [BitstringEncoding β] (a : Bits) (b : β) :
    fstW (bitEncode (a, b)) = a := by
  rw [encode_pair, fstW_delimit]

private theorem sndW_pair (a b : Bits) : sndW (bitEncode (a, b)) = b := by
  simp [sndW, encode_pair, field_delimit, unframeBits_encode]

private theorem tail_pair {β : Type} [BitstringEncoding β] (a : Bits) (b : β) :
    field false true (bitEncode (a, b)) = bitEncode b := by
  rw [encode_pair, tail_delimit]

private theorem tail_cons (a : Bits) (l : List Bits) :
    field false true (bitEncode (a :: l)) = bitEncode l := by
  rw [encode_cons, tail_delimit]

private theorem skipW_encode : ∀ (l : ℕ) (ws : List Bits), l ≤ ws.length →
    skipW l (bitEncode ws) = bitEncode (ws.drop l)
  | 0, _, _ => rfl
  | l + 1, [], h => by simp at h
  | l + 1, w :: ws, h => by
      simp only [skipW, tail_cons, List.drop_succ_cons]
      exact skipW_encode l ws (by simpa using h)

private theorem witW_encode (x : Bits) (ws : List Bits) (l : ℕ) (hl : l < ws.length) :
    witW l (bitEncode (x, ws)) = ws.getD l [] := by
  rw [witW, tail_pair, skipW_encode l ws hl.le, List.drop_eq_getElem_cons hl, encode_cons,
    fstW_delimit, List.getD_eq_getElem _ _ hl]

private theorem readW_encode : ∀ ws : List Bits, readW ws.length (bitEncode ws) = ws
  | [] => rfl
  | w :: ws => by
      simp only [List.length_cons, readW, tail_cons, readW_encode ws]
      rw [encode_cons, fstW_delimit]

private theorem length_encode (a : Bits) : (bitEncode a).length = 3 * a.length := by
  rw [Cslib.Complexity.DenseSAT.Converter.bitEncode_list]
  induction a with
  | nil => rfl
  | cons b a ih =>
    simp only [Cslib.Complexity.DenseSAT.Converter.encSnd, List.flatMap_cons,
      List.length_append, List.length_cons, List.length_nil] at ih ⊢
    omega

private theorem length_pair (a b : Bits) :
    (bitEncode (a, b)).length = 6 * a.length + 1 + 3 * b.length := by
  rw [encode_pair, List.length_append, length_delimit, length_encode, length_encode]
  ring

/-! ### Polynomial-time pieces -/

private theorem polyId : IsPolyTime (fun s : Bits => s) := polyDecode polyEncode

private theorem polyFstW : IsPolyTime fstW := (polyField _ _).comp (polyBlocks _ _ _)

private theorem polySndW : IsPolyTime sndW := (polyField _ _).comp (polyBlocks _ _ _)

private theorem polySkipW : ∀ n, IsPolyTime (skipW n)
  | 0 => polyId
  | n + 1 => (polyField false true).comp (polySkipW n)

private theorem polyWitW (l : ℕ) : IsPolyTime (witW l) :=
  ((polyField false true).comp (polySkipW l)).comp polyFstW

private theorem polyPairOf {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {f : Bits → α} {g : Bits → β} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun s => (f s, g s)) := by
  apply polyDecode
  change IsPolyTime (fun s => delimit (bitEncode (f s)) ++ bitEncode (g s))
  exact polyAppend ((hf.comp polyEncode).comp polyDelimit) (hg.comp polyEncode)

private theorem polyConsOf {α : Type} [BitstringEncoding α]
    {f : Bits → α} {g : Bits → List α} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun s => f s :: g s) := by
  apply polyDecode
  change IsPolyTime (fun s => delimit (bitEncode (f s)) ++ bitEncode (g s))
  exact polyAppend ((hf.comp polyEncode).comp polyDelimit) (hg.comp polyEncode)

private theorem polyReadW : ∀ k, IsPolyTime (readW k)
  | 0 => polyDecode (polyConst [])
  | k + 1 => polyConsOf polyFstW ((polyField false true).comp (polyReadW k))

private theorem polyLeOf {a b : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime (fun s => decide ((a s).length ≤ (b s).length)) :=
  (polyPairOf hb ha).comp polyLengthLe

private theorem polyNot : IsPolyTime (fun b : Bool => !b) := by
  have hh : IsPolyTime (fun s : Bits => s.headD false) :=
    isPolyTime_dup.comp (isPolyTime_heads fun a _ => a)
  exact polyFromRaw (compl_mem_P hh) (fun b => by cases b <;> rfl)

/-! ### Guarding the witness lengths -/

-- On raw encodings: the first witness from position `j` on that is longer than `cw` decides
-- the value, false for an existential block and true for a universal one; if there is none,
-- `base` decides.
private def gRaw (cw : Bits → Bits) (base : Bits → Bool) : ℕ → ℕ → Bool → Bits → Bool
  | 0, _, _ => base
  | k + 1, j, ex => fun s =>
      bif decide ((witW j s).length ≤ (cw s).length) then gRaw cw base k (j + 1) (!ex) s
      else !ex

-- The same guard on a decoded list of witnesses, with bound `c` and final value `v`.
private def gSem (c : ℕ) (v : Bool) : ℕ → ℕ → Bool → List Bits → Bool
  | 0, _, _, _ => v
  | k + 1, j, ex, ws =>
      bif decide ((ws.getD j []).length ≤ c) then gSem c v k (j + 1) (!ex) ws else !ex

private theorem polyGRaw {cw : Bits → Bits} {base : Bits → Bool} (hcw : IsPolyTime cw)
    (hbase : IsPolyTime base) : ∀ k j ex, IsPolyTime (gRaw cw base k j ex)
  | 0, _, _ => hbase
  | k + 1, j, ex =>
      IsPolyTime.combine (fun a g => bif a then g else !ex) (polyLeOf (polyWitW j) hcw)
        (polyGRaw hcw hbase k (j + 1) (!ex))

private theorem gRaw_encode (cw : Bits → Bits) (base : Bits → Bool) (x : Bits)
    (ws : List Bits) (c : ℕ) (hc : (cw (bitEncode (x, ws))).length = c) :
    ∀ k j ex, j + k ≤ ws.length →
      gRaw cw base k j ex (bitEncode (x, ws)) = gSem c (base (bitEncode (x, ws))) k j ex ws
  | 0, _, _, _ => rfl
  | k + 1, j, ex, h => by
      simp only [gRaw, gSem, hc, witW_encode x ws j (by omega)]
      rw [gRaw_encode cw base x ws c hc k (j + 1) (!ex) (by omega)]

private theorem gSem_cons (c : ℕ) (v : Bool) (w : Bits) :
    ∀ k j ex (r : List Bits), gSem c v k (j + 1) ex (w :: r) = gSem c v k j ex r
  | 0, _, _, _ => rfl
  | k + 1, j, ex, r => by
      simp only [gSem, List.getD_cons_succ, gSem_cons c v w k (j + 1)]

private theorem gSem_zero_cons (c : ℕ) (v : Bool) (w : Bits) (k : ℕ) (ex : Bool)
    (r : List Bits) :
    gSem c v (k + 1) 0 ex (w :: r) =
      bif decide (w.length ≤ c) then gSem c v k 0 (!ex) r else !ex := by
  simp only [gSem, List.getD_cons_zero, gSem_cons]

/-! ### Alternating quantifiers -/

private theorem altQuant_congr (b b' : ℕ → ℕ) (x x' : Bits) (hb : b x.length = b' x'.length) :
    ∀ (k : ℕ) (ex : Bool) (R R' : Bits × List Bits → Bool),
      (∀ ws : List Bits, ws.length = k → R (x, ws) = R' (x', ws)) →
      (AltQuant b k ex R x ↔ AltQuant b' k ex R' x')
  | 0, _, R, R', h => by
      simp only [AltQuant]
      rw [h [] rfl]
  | k + 1, true, R, R', h => by
      simp only [AltQuant, hb]
      exact exists_congr fun w => and_congr_right fun _ =>
        altQuant_congr b b' x x' hb k false _ _ fun ws hws => h (w :: ws) (by simp [hws])
  | k + 1, false, R, R', h => by
      simp only [AltQuant, hb]
      exact forall_congr' fun w => imp_congr_right fun _ =>
        altQuant_congr b b' x x' hb k true _ _ fun ws hws => h (w :: ws) (by simp [hws])

private theorem altQuant_const (b : ℕ → ℕ) (x : Bits) (v : Bool) :
    ∀ (k : ℕ) (ex : Bool), AltQuant b k ex (fun _ => v) x ↔ v = true
  | 0, _ => Iff.rfl
  | k + 1, true => by
      simp only [AltQuant, altQuant_const b x v k false]
      exact ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨[], by simp, h⟩⟩
  | k + 1, false => by
      simp only [AltQuant, altQuant_const b x v k true]
      exact ⟨fun h => h [] (by simp), fun h _ _ => h⟩

private theorem altQuant_not (b : ℕ → ℕ) (x : Bits) :
    ∀ (k : ℕ) (ex : Bool) (R : Bits × List Bits → Bool),
      AltQuant b k ex (fun q => !R q) x ↔ ¬ AltQuant b k (!ex) R x
  | 0, _, R => by simp [AltQuant]
  | k + 1, true, R => by
      simp only [AltQuant, Bool.not_true, altQuant_not b x k false, Bool.not_false, not_forall,
        exists_prop]
  | k + 1, false, R => by
      simp only [AltQuant, Bool.not_false, altQuant_not b x k true, Bool.not_true, not_exists,
        not_and]

-- With a bound `c ≤ B`, guarding the witnesses against `c` and quantifying up to `B` is the
-- same as quantifying up to `c`.
private theorem altQuant_gSem (B c : ℕ) (hc : c ≤ B) (x : Bits) :
    ∀ (k : ℕ) (ex : Bool) (R : Bits × List Bits → Bool),
      AltQuant (fun _ => B) k ex (fun q => gSem c (R q) k 0 ex q.2) x ↔
        AltQuant (fun _ => c) k ex R x
  | 0, _, _ => Iff.rfl
  | k + 1, true, R => by
      simp only [AltQuant, gSem_zero_cons]
      refine exists_congr fun w => ?_
      by_cases hw : w.length ≤ c
      · simp only [hw, decide_true, Bool.cond_true, Bool.not_true, true_and,
          show w.length ≤ B from hw.trans hc]
        exact altQuant_gSem B c hc x k false fun p => R (p.1, w :: p.2)
      · simp only [hw, decide_false, Bool.cond_false, Bool.not_true, false_and, iff_false]
        rw [altQuant_const]
        simp
  | k + 1, false, R => by
      simp only [AltQuant, gSem_zero_cons]
      refine forall_congr' fun w => ?_
      by_cases hw : w.length ≤ c
      · simp only [hw, decide_true, Bool.cond_true, Bool.not_false, forall_const,
          show w.length ≤ B from hw.trans hc]
        exact altQuant_gSem B c hc x k true fun p => R (p.1, w :: p.2)
      · simp only [hw, decide_false, Bool.cond_false, Bool.not_false, false_imp_iff, iff_true]
        intro _
        rw [altQuant_const]

/-! ### Closure properties of the levels -/

private theorem not_mem_PiK {k : ℕ} {L : DecisionProblem} (h : L ∈ SigmaK k) :
    (fun x => !L x) ∈ PiK k := by
  obtain ⟨p, R, hR, hL⟩ := h
  refine ⟨p, fun q => !R q, hR.comp polyNot, fun x => ?_⟩
  rw [altQuant_not, Bool.not_false, ← hL x]
  simp

private theorem not_mem_SigmaK {k : ℕ} {L : DecisionProblem} (h : L ∈ PiK k) :
    (fun x => !L x) ∈ SigmaK k := by
  obtain ⟨p, R, hR, hL⟩ := h
  refine ⟨p, fun q => !R q, hR.comp polyNot, fun x => ?_⟩
  rw [altQuant_not, Bool.not_true, ← hL x]
  simp

-- The predicate that ignores the first witness and reads the next `k`.
private theorem polyDropFirst (k : ℕ) {R : Bits × List Bits → Bool} (hR : IsPolyTime R) :
    IsPolyTime (fun t : Bits × List Bits =>
      R (fstW (bitEncode t), readW k (field false true (field false true (bitEncode t))))) :=
  polyFromRaw ((polyPairOf polyFstW
    (((polyField _ _).comp (polyField _ _)).comp (polyReadW k))).comp hR) (fun _ => rfl)

private theorem dropFirst_eq (k : ℕ) (R : Bits × List Bits → Bool) (x w : Bits)
    (ws : List Bits) (hws : ws.length = k) :
    R (fstW (bitEncode (x, w :: ws)), readW k (field false true (field false true
      (bitEncode (x, w :: ws))))) = R (x, ws) := by
  rw [fstW_pair, tail_pair, tail_cons, ← hws, readW_encode]

-- A quantifier block in front that the predicate ignores changes nothing.
private theorem altQuant_dropFirst (p : Polynomial ℕ) (R : Bits × List Bits → Bool) (k : ℕ)
    (ex : Bool) (x : Bits) :
    AltQuant (fun n => p.eval n) (k + 1) (!ex) (fun t => R (fstW (bitEncode t),
      readW k (field false true (field false true (bitEncode t))))) x ↔
        AltQuant (fun n => p.eval n) k ex R x := by
  have key (w : Bits) := altQuant_congr (fun n => p.eval n) (fun n => p.eval n) x x rfl k ex
    (fun r => R (fstW (bitEncode (r.1, w :: r.2)),
      readW k (field false true (field false true (bitEncode (r.1, w :: r.2)))))) R
    (fun ws hws => dropFirst_eq k R x w ws hws)
  cases ex
  · simp only [Bool.not_false, AltQuant, key]
    exact ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨[], by simp, h⟩⟩
  · simp only [Bool.not_true, AltQuant, key]
    exact ⟨fun h => h [] (by simp), fun h _ _ => h⟩

private theorem sigma_subset_pi_succ (k : ℕ) : SigmaK k ⊆ PiK (k + 1) := by
  rintro L ⟨p, R, hR, hL⟩
  exact ⟨p, _, polyDropFirst k hR, fun x => (hL x).trans (altQuant_dropFirst p R k true x).symm⟩

private theorem pi_subset_sigma_succ (k : ℕ) : PiK k ⊆ SigmaK (k + 1) := by
  rintro L ⟨p, R, hR, hL⟩
  exact ⟨p, _, polyDropFirst k hR, fun x => (hL x).trans (altQuant_dropFirst p R k false x).symm⟩

-- A level `k + 1` language is an existential quantifier over a level `k` universal language
-- of pairs.
private theorem peel {k : ℕ} {L : DecisionProblem} (hL : L ∈ SigmaK (k + 1)) :
    ∃ q : Polynomial ℕ, ∃ M ∈ PiK k, ∀ x : Bits,
      L x = true ↔ ∃ w : Bits, w.length ≤ q.eval x.length ∧ M (bitEncode (x, w)) = true := by
  classical
  obtain ⟨p, R, hR, hL⟩ := hL
  let cw : Bits → Bits := fun s => List.replicate (p.eval (fstW (fstW s)).length) false
  let base : Bits → Bool := fun s =>
    R (fstW (fstW s), sndW (fstW s) :: readW k (field false true s))
  have hcw : IsPolyTime cw := (polyFstW.comp polyFstW).comp (polySize p)
  have hbase : IsPolyTime base := (polyPairOf (polyFstW.comp polyFstW)
    (polyConsOf (polyFstW.comp polySndW) ((polyField _ _).comp (polyReadW k)))).comp hR
  obtain ⟨B, hB⟩ := IsPolyTime.length_bound (polyFstW.comp (polySize p))
  refine ⟨p, fun y => decide (AltQuant (fun n => p.eval n) k false
    (fun r => R (r.1, sndW y :: r.2)) (fstW y)), ⟨B, fun t => gRaw cw base k 0 false
      (bitEncode t), polyFromRaw (polyGRaw hcw hbase k 0 false) (fun _ => rfl), fun y => ?_⟩,
    fun x => ?_⟩
  · have hc : p.eval (fstW y).length ≤ B.eval y.length := by simpa using hB y
    rw [decide_eq_true_iff, altQuant_congr (fun n => B.eval n) (fun _ => B.eval y.length) y y
      rfl k false _ (fun q => gSem (p.eval (fstW y).length) (R (fstW y, sndW y :: q.2)) k 0
        false q.2), altQuant_gSem _ _ hc y k false (fun q => R (fstW y, sndW y :: q.2))]
    · exact altQuant_congr (fun n => p.eval n) (fun _ => p.eval (fstW y).length) (fstW y) y rfl
        k false _ _ fun _ _ => rfl
    · intro ws hws
      have hl : (cw (bitEncode (y, ws))).length = p.eval (fstW y).length := by
        simp [cw, fstW_pair]
      rw [gRaw_encode cw base y ws _ hl k 0 false (by omega)]
      simp only [base, fstW_pair, tail_pair, ← hws, readW_encode]
  · rw [hL x]
    simp only [AltQuant, fstW_pair, sndW_pair, decide_eq_true_eq]

-- An existential quantifier over a level `j + 1` existential language of pairs stays at
-- level `j + 1`: the two leading existential blocks merge into one.
private theorem exists_mem {j : ℕ} {M : DecisionProblem} (hM : M ∈ SigmaK (j + 1))
    (q : Polynomial ℕ) {L : DecisionProblem}
    (hL : ∀ x : Bits,
      L x = true ↔ ∃ w : Bits, w.length ≤ q.eval x.length ∧ M (bitEncode (x, w)) = true) :
    L ∈ SigmaK (j + 1) := by
  obtain ⟨p, R, hR, hM⟩ := hM
  -- The predicate reads `s = bitEncode (x, u :: r)`, where the first witness `u` encodes the
  -- pair of the two merged witnesses `(w, v)` and `r` holds the remaining `j` witnesses. It
  -- checks the bounds of `w` and `v`, guards `r` against the bound for `(x, w)`, and runs `R`.
  let yS : Bits → Bits := fun s => bitEncode (fstW s, fstW (witW 0 s))
  let cw : Bits → Bits := fun s => List.replicate (p.eval (yS s).length) false
  let qw : Bits → Bits := fun s => List.replicate (q.eval (fstW s).length) false
  let valid : Bits → Bool := fun s =>
    decide ((fstW (witW 0 s)).length ≤ (qw s).length) &&
      decide ((sndW (witW 0 s)).length ≤ (cw s).length)
  let base : Bits → Bool := fun s =>
    R (yS s, sndW (witW 0 s) :: readW j (field false true (field false true s)))
  let G : Bits → Bool := fun s => valid s && gRaw cw base j 1 false s
  have hyS : IsPolyTime yS := (polyPairOf polyFstW ((polyWitW 0).comp polyFstW)).comp polyEncode
  have hcw : IsPolyTime cw := hyS.comp (polySize p)
  have hqw : IsPolyTime qw := polyFstW.comp (polySize q)
  have hvalid : IsPolyTime valid := IsPolyTime.combine Bool.and
    (polyLeOf ((polyWitW 0).comp polyFstW) hqw) (polyLeOf ((polyWitW 0).comp polySndW) hcw)
  have hbase : IsPolyTime base := (polyPairOf hyS (polyConsOf ((polyWitW 0).comp polySndW)
    (((polyField _ _).comp (polyField _ _)).comp (polyReadW j)))).comp hR
  have hG : IsPolyTime G := IsPolyTime.combine Bool.and hvalid (polyGRaw hcw hbase j 1 false)
  let ℓ : Polynomial ℕ := Polynomial.C 6 * Polynomial.X + Polynomial.C 1 + Polynomial.C 3 * q
  let C : Polynomial ℕ := p.comp ℓ
  let D : Polynomial ℕ := Polynomial.C 6 * q + Polynomial.C 1 + Polynomial.C 4 * C
  have hℓ (n : ℕ) : ℓ.eval n = 6 * n + 1 + 3 * q.eval n := by simp [ℓ]
  have hC (n : ℕ) : C.eval n = p.eval (6 * n + 1 + 3 * q.eval n) := by simp [C, hℓ]
  have hD (n : ℕ) : D.eval n = 6 * q.eval n + 1 + 4 * C.eval n := by simp [D]
  refine ⟨D, fun t => G (bitEncode t), polyFromRaw hG (fun _ => rfl), fun x => ?_⟩
  -- For a fixed first witness `u`, the rest of the quantifier prefix.
  have inner (u : Bits) :
      AltQuant (fun n => D.eval n) j false (fun r => G (bitEncode (r.1, u :: r.2))) x ↔
        ((fstW u).length ≤ q.eval x.length ∧
          (sndW u).length ≤ p.eval (bitEncode (x, fstW u)).length) ∧
        AltQuant (fun n => p.eval n) j false (fun r => R (r.1, sndW u :: r.2))
          (bitEncode (x, fstW u)) := by
    set c := p.eval (bitEncode (x, fstW u)).length with hc
    have hval (r : List Bits) : valid (bitEncode (x, u :: r)) =
        (decide ((fstW u).length ≤ q.eval x.length) && decide ((sndW u).length ≤ c)) := by
      simp [valid, qw, cw, yS, fstW_pair, witW_encode x (u :: r) 0 (by simp), ← hc]
    by_cases hV : (fstW u).length ≤ q.eval x.length ∧ (sndW u).length ≤ c
    · simp only [hV, and_self, true_and]
      have hcD : c ≤ D.eval x.length := by
        have h1 : (bitEncode (x, fstW u)).length ≤ 6 * x.length + 1 + 3 * q.eval x.length := by
          rw [length_pair]; omega
        have h2 := MetaMathlibExt.TM2Composition.eval_mono p h1
        rw [hD, hC]; omega
      rw [altQuant_congr (fun n => D.eval n) (fun _ => D.eval x.length) x x rfl j false _
        (fun q' => gSem c (R (bitEncode (x, fstW u), sndW u :: q'.2)) j 0 false q'.2),
        altQuant_gSem _ _ hcD x j false (fun q' => R (bitEncode (x, fstW u), sndW u :: q'.2))]
      · exact altQuant_congr (fun _ => c) (fun n => p.eval n) x (bitEncode (x, fstW u)) hc j
          false _ _ fun _ _ => rfl
      · intro r hr
        have hl : (cw (bitEncode (x, u :: r))).length = c := by
          simp [cw, yS, fstW_pair, witW_encode x (u :: r) 0 (by simp), hc]
        simp only [G, hval, hV.1, hV.2, decide_true, Bool.true_and]
        rw [gRaw_encode cw base x (u :: r) c hl j 1 false (by simp [hr]; omega), gSem_cons]
        simp only [base, yS, fstW_pair, witW_encode x (u :: r) 0 (by simp), List.getD_cons_zero,
          tail_pair, tail_cons, ← hr, readW_encode]
    · simp only [hV, false_and, iff_false]
      rw [altQuant_congr (fun n => D.eval n) (fun n => D.eval n) x x rfl j false _
        (fun _ => false) fun r _ => by
          simp only [G, hval]
          rw [Bool.and_assoc]
          by_cases h1 : (fstW u).length ≤ q.eval x.length
          · simp [h1, show ¬ (sndW u).length ≤ c from fun h2 => hV ⟨h1, h2⟩]
          · simp [h1], altQuant_const]
      simp
  rw [hL x]
  simp only [AltQuant, inner, hM]
  constructor
  · rintro ⟨w, hw, v, hv, h⟩
    refine ⟨bitEncode (w, v), ?_, ⟨?_, ?_⟩, ?_⟩
    · have h2 := MetaMathlibExt.TM2Composition.eval_mono p
        (show (bitEncode (x, w)).length ≤ 6 * x.length + 1 + 3 * q.eval x.length by
          rw [length_pair]; omega)
      rw [length_pair, hD, hC]
      omega
    · rwa [fstW_pair]
    · rwa [fstW_pair, sndW_pair]
    · rwa [fstW_pair, sndW_pair]
  · rintro ⟨u, -, ⟨hw, hv⟩, h⟩
    exact ⟨fstW u, hw, sndW u, hv, h⟩

/-! ### The collapse -/

/-- **Collapse of the polynomial hierarchy.** For every $i \ge 1$, if the $i$-th
existential and universal levels of the polynomial hierarchy coincide
($\Sigma^p_i = \Pi^p_i$), then the hierarchy collapses to that level:
$\mathsf{PH} = \Sigma^p_i$. The page's remark that $\mathsf{P} = \mathsf{NP}$
gives $\mathsf{PH} = \mathsf{P}$ is the same argument at the first level.

Source: S. Arora and B. Barak, _Computational Complexity: A Modern Approach_,
web draft of 2007-01-08, `https://theory.cs.princeton.edu/complexity/`,
Section 5.2 and Theorem 5.6, part 1. -/
theorem ph_eq_SigmaK_of_SigmaK_eq_PiK (i : ℕ)
    (hi : 1 ≤ i)
    (heq : Cslib.Complexity.Classes.SigmaK i = Cslib.Complexity.Classes.PiK i) :
    Cslib.Complexity.Classes.PH = Cslib.Complexity.Classes.SigmaK i := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  have low (d : ℕ) (hd : d ≤ j + 1) :
      SigmaK (j + 1 - d) ⊆ SigmaK (j + 1) ∧ PiK (j + 1 - d) ⊆ SigmaK (j + 1) := by
    induction d with
    | zero => exact ⟨subset_rfl, by rw [Nat.sub_zero, heq]⟩
    | succ d ih =>
      obtain ⟨h1, h2⟩ := ih (by omega)
      rw [show j + 1 - d = j + 1 - (d + 1) + 1 by omega] at h1 h2
      exact ⟨(sigma_subset_pi_succ _).trans h2, (pi_subset_sigma_succ _).trans h1⟩
  have high (d : ℕ) : SigmaK (j + 1 + d) ⊆ SigmaK (j + 1) ∧ PiK (j + 1 + d) ⊆ PiK (j + 1) := by
    induction d with
    | zero => exact ⟨subset_rfl, subset_rfl⟩
    | succ d ih =>
      have hS : SigmaK (j + 1 + (d + 1)) ⊆ SigmaK (j + 1) := by
        intro L hL
        obtain ⟨q, M, hM, hLM⟩ := peel (k := j + 1 + d) hL
        exact exists_mem (by rw [heq]; exact ih.2 hM) q hLM
      refine ⟨hS, fun L hL => ?_⟩
      simpa using not_mem_PiK (hS (not_mem_SigmaK hL))
  refine Set.Subset.antisymm (fun L hL => ?_) (fun L hL => Set.mem_iUnion.mpr ⟨j + 1, hL⟩)
  obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hL
  rcases Nat.le_total k (j + 1) with h | h
  · have := (low (j + 1 - k) (by omega)).1
    rw [show j + 1 - (j + 1 - k) = k by omega] at this
    exact this hk
  · have := (high (k - (j + 1))).1
    rw [show j + 1 + (k - (j + 1)) = k by omega] at this
    exact this hk


/-! ### Completeness for the union of the levels -/

-- A longer image may need a larger witness budget. `B` pays for that budget as a function
-- of the original input length; the first witness violating the original bound determines
-- the truth value with the correct polarity at its particular quantifier.
private theorem preimage_blocks {f : Bits → Bits} (hf : IsPolyTime f) (p : Polynomial ℕ)
    (k : ℕ) (ex : Bool) {R : Bits × List Bits → Bool} (hR : IsPolyTime R) :
    ∃ (B : Polynomial ℕ) (T : Bits × List Bits → Bool), IsPolyTime T ∧ ∀ x,
      AltQuant p.eval k ex R (f x) ↔ AltQuant B.eval k ex T x := by
  let cw : Bits → Bits := fun s => List.replicate (p.eval (f (fstW s)).length) false
  let check : Bits → Bool := fun s => R (f (fstW s), readW k (field false true s))
  have hcw : IsPolyTime cw := (polyFstW.comp hf).comp (polySize p)
  have hcheck : IsPolyTime check := (polyPairOf (polyFstW.comp hf)
    ((polyField false true).comp (polyReadW k))).comp hR
  obtain ⟨B, hB⟩ := IsPolyTime.length_bound (hf.comp (polySize p))
  refine ⟨B, fun t => gRaw cw check k 0 ex (bitEncode t),
    polyFromRaw (polyGRaw hcw hcheck k 0 ex) (fun _ => rfl), fun x => ?_⟩
  let c := p.eval (f x).length
  have hc : c ≤ B.eval x.length := by simpa [c] using hB x
  let V : Bits × List Bits → Bool := fun t => R (f t.1, t.2)
  have h₁ := altQuant_congr p.eval (fun _ => c) (f x) x rfl k ex R V (fun _ _ => rfl)
  have h₂ := altQuant_gSem (B.eval x.length) c hc x k ex V
  refine h₁.trans (h₂.symm.trans ?_)
  apply altQuant_congr (fun _ => B.eval x.length) B.eval x x rfl k ex
  intro ws hws
  have hl : (cw (bitEncode (x,ws))).length = c := by simp [cw, c, fstW_pair]
  rw [gRaw_encode cw check x ws c hl k 0 ex (by omega)]
  simp only [check, V, fstW_pair, tail_pair, ← hws, readW_encode]

/-- **Polynomial-time preimages preserve each existential hierarchy level.** For binary
languages $A,B$ and any natural $k$, suppose $B\in\Sigma_k^p$ and there is a deterministic
polynomial-time map $f$ with $A(x)=B(f(x))$ on every word. Then $A\in\Sigma_k^p$. A level-$k$
verifier here uses $k$ alternating blocks starting existentially, each ranging over words up to
a polynomial length bound, followed by a polynomial-time Boolean predicate.

Source: Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
8 January 2007 web draft, proof of Claim 5.7, p. 94,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The proof uses closure under polynomial
reductions. The verifier with upper-bounded blocks and explicit length guards, including
level zero, is proved here. -/
theorem _root_.Cslib.Complexity.Classes.sigmaK_of_polyManyOneRed {k : ℕ} {A B : DecisionProblem}
    (h : Cslib.Complexity.PolyManyOneRed A B) (hB : B ∈ SigmaK k) : A ∈ SigmaK k := by
  obtain ⟨f, hf, spec⟩ := h
  obtain ⟨p, R, hR, sem⟩ := hB
  obtain ⟨q, T, hT, he⟩ := preimage_blocks hf p k true hR
  exact ⟨q, T, hT, fun x => (spec x) ▸ (sem (f x)).trans (he x)⟩

/-- **A complete binary language collapses the polynomial hierarchy to its own level.**
Suppose $B$ lies in the $k$th existential polynomial-hierarchy level, and every binary language
in the polynomial hierarchy has a polynomial-time many-one reduction to $B$. Then the whole
hierarchy equals $\Sigma_k^p$. A many-one reduction maps each input to one target word and
preserves membership in both directions. The hierarchy is the union over the finite levels.

Source: Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
8 January 2007 web draft, Claim 5.7, p. 94, <https://theory.cs.princeton.edu/complexity/book.pdf>.
The text concludes collapse to some level that contains the complete language. The statement
with a specified level $k$, including $k=0$, is proved here. -/
theorem _root_.Cslib.Complexity.Classes.ph_eq_level_of_complete {k : ℕ} {B : DecisionProblem}
    (hB : B ∈ SigmaK k) (hard : ∀ A ∈ PH, Cslib.Complexity.PolyManyOneRed A B) : PH = SigmaK k :=
  Set.Subset.antisymm (fun A hA => sigmaK_of_polyManyOneRed (hard A hA) hB)
    (fun _ h => Set.mem_iUnion.mpr ⟨k, h⟩)

/-- **Existence of a complete problem implies a finite-level collapse.** Suppose there is a
binary language in the polynomial hierarchy to which every binary language in that hierarchy
reduces by a deterministic polynomial-time many-one map. Then some finite existential level
$\Sigma_k^p$ equals the entire hierarchy. No assumption is made about $\mathsf P=\mathsf{NP}$.

Source: Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
8 January 2007 web draft, Claim 5.7, p. 94, <https://theory.cs.princeton.edu/complexity/book.pdf>.
The source states collapse if a PH-complete language exists; this is proved here for the
machine-checked bitstring many-one relations and bounded-witness hierarchy. -/
theorem _root_.Cslib.Complexity.Classes.exists_level_of_ph_complete
    (hc : ∃ B ∈ PH, ∀ A ∈ PH, Cslib.Complexity.PolyManyOneRed A B) : ∃ k, PH = SigmaK k := by
  obtain ⟨B, hb, h⟩ := hc
  obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hb
  exact ⟨k, ph_eq_level_of_complete hk h⟩

end Cslib.PolynomialHierarchyCollapseWanted
