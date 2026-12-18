/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.OneInThreeSatDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Karp.MinOnesThreeSat
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import CSLibExt.Computability.Complexity.Preimage
import Mathlib.Data.List.ModifyLast
import MathlibExt.Computability.TuringMachine.Composition

/-!
# 1-IN-3-SAT belongs to NP

`oneInThreeSat_mem_NP` proves that 1-IN-3-SAT belongs to NP by a polynomial-time many-one
reduction to MINIMUM ONES 3-SAT, which belongs to NP
(`MetaMathlibExt.Complexity.NPComplete.MinOnesThreeSat.minOnesThreeSat_npComplete`).

A clause $(\ell_0, \ell_1, \ell_2)$ has exactly one true position exactly when the five clauses
$(\ell_0, \ell_1, \ell_2)$, $(\lnot\ell_0, \lnot\ell_1, \ell_2)$,
$(\lnot\ell_0, \ell_1, \lnot\ell_2)$, $(\ell_0, \lnot\ell_1, \lnot\ell_2)$ and
$(\lnot\ell_0, \lnot\ell_1, \lnot\ell_2)$ all hold: the first rules out the case of no true
position, and each of the others rules out one pattern of two or three true positions. Only the
truth values of the three positions matter, so this holds also when positions share a variable.
The reduction maps an instance $(n, \varphi)$ to the instance $(n, \psi, n)$ of
MINIMUM ONES 3-SAT, where $\psi$ lists, for each of these five sign patterns, the clauses of
$\varphi$ with the literals at the negated positions negated. The first copy is $\varphi$ itself,
and negating literals changes neither the length of a clause nor its variables, so
$(n, \psi, n)$ is well formed exactly when $(n, \varphi)$ is. An assignment to $n$ variables sets
at most $n$ of them to true, so the bound $n$ is no constraint.

Each copy of $\varphi$ differs from $\varphi$ only in the polarity bits of some literals, which
end the payloads of the literals' frames. A finite-state scan inside the frames of the encoding
writes it (`Cslib.Complexity.PolynomialEncoding.FrameMap.frameMap`), copying the binary variable
indices as they stand, canonical or not; the bound is a copy of the payload that encodes $n$.
Input that does not decode goes to the empty bit string, which does not decode as an instance of
MINIMUM ONES 3-SAT.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.OneInThreeSat

open MetaMathlibExt BitstringEncoding ComplexityTheory Cslib.Logic.LegacyPL
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop Cslib.Complexity.PolynomialEncoding.FrameMap
open MetaMathlibExt.Complexity.NPComplete.MinOnesThreeSat
  (MinOnesThreeSatInstance MinOnesThreeSatFeasible minOnesThreeSatDec)

/-! ### The clause gadget -/

-- The position after `i`, stopping at `3`: sign patterns read the positions `0`, `1` and `2`.
private def bump (i : Fin 4) : Fin 4 := ⟨min (i.val + 1) 3, by omega⟩

-- Negate the literals of a clause at the positions `j` with `s[j]` true, numbering the positions
-- from `i` and stopping at `3`.
private def flipClause (s : List Bool) : Fin 4 → CNFClause → CNFClause
  | _, [] => []
  | i, l :: c => (l.1, xor (s.getD i false) l.2) :: flipClause s (bump i) c

-- The five sign patterns: no negation, and negation at two or at all three of the positions.
private def signs : List (List Bool) :=
  [[false, false, false], [true, true, false], [true, false, true], [false, true, true],
    [true, true, true]]

-- The formula of the MINIMUM ONES 3-SAT instance: one copy of `φ` per sign pattern.
private def gadget (φ : CNF) : CNF := signs.flatMap fun s => φ.map (flipClause s 0)

private theorem length_flipClause (s : List Bool) (i : Fin 4) (c : CNFClause) :
    (flipClause s i c).length = c.length := by
  induction c generalizing i <;> simp [flipClause, *]

private theorem forall_flipClause (s : List Bool) (i : Fin 4) (c : CNFClause) (n : ℕ) :
    (∀ l ∈ flipClause s i c, l.1 < n) ↔ ∀ l ∈ c, l.1 < n := by
  induction c generalizing i with
  | nil => simp [flipClause]
  | cons l c ih => simp only [flipClause, List.forall_mem_cons, ih]

private theorem wellFormed_gadget (n : ℕ) (φ : CNF) :
    MinOnesThreeSat.WellFormed (n, gadget φ, n) ↔ WellFormed (n, φ) := by
  simp only [MinOnesThreeSat.WellFormed, WellFormed, gadget, List.mem_flatMap, List.mem_map]
  constructor
  · intro h c hc
    have h' := h _ ⟨_, List.mem_cons_self, c, hc, rfl⟩
    rwa [length_flipClause, forall_flipClause] at h'
  · rintro h _ ⟨s, -, c, hc, rfl⟩
    rw [length_flipClause, forall_flipClause]
    exact h c hc

-- A clause of three literals has exactly one true position exactly when its five sign-pattern
-- copies are all satisfied.
private theorem exactlyOne_iff (v : ℕ → Bool) (l₀ l₁ l₂ : ℕ × Bool) :
    (∃ k < [l₀, l₁, l₂].length, CNFLiteral.Satisfies v ([l₀, l₁, l₂].getD k (0, false)) ∧
      ∀ j < [l₀, l₁, l₂].length,
        CNFLiteral.Satisfies v ([l₀, l₁, l₂].getD j (0, false)) → j = k) ↔
      ∀ s ∈ signs, CNFClause.Satisfies v (flipClause s 0 [l₀, l₁, l₂]) := by
  obtain ⟨x₀, b₀⟩ := l₀
  obtain ⟨x₁, b₁⟩ := l₁
  obtain ⟨x₂, b₂⟩ := l₂
  simp only [List.length_cons, List.length_nil, Nat.exists_lt_succ_left, Nat.forall_lt_succ_left,
    List.getD_cons_zero, List.getD_cons_succ, CNFLiteral.Satisfies, signs, List.forall_mem_cons,
    flipClause, CNFClause.Satisfies]
  cases h₀ : v x₀ <;> cases h₁ : v x₁ <;> cases h₂ : v x₂ <;> cases b₀ <;> cases b₁ <;> cases b₂ <;>
    simp [bump, h₀, h₁, h₂]

private theorem feasible_gadget {n : ℕ} {φ : CNF} (hw : WellFormed (n, φ)) :
    MinOnesThreeSatFeasible (n, gadget φ, n) ↔ OneInThreeSatFeasible (n, φ) := by
  refine exists_congr fun a => and_congr_right fun ha => ?_
  have hk : (a.filter fun b => b).length ≤ n := (List.length_filter_le _ _).trans ha.le
  simp only [and_iff_left hk, CNF.Satisfies, gadget, List.mem_flatMap, List.mem_map]
  constructor
  · intro h c hc
    obtain ⟨l₀, l₁, l₂, rfl⟩ := List.length_eq_three.mp (hw c hc).1
    exact (exactlyOne_iff _ l₀ l₁ l₂).mpr fun s hs => h _ ⟨s, hs, _, hc, rfl⟩
  · rintro h _ ⟨s, hs, c, hc, rfl⟩
    obtain ⟨l₀, l₁, l₂, rfl⟩ := List.length_eq_three.mp (hw c hc).1
    exact (exactlyOne_iff _ l₀ l₁ l₂).mp (h _ hc) s hs

/-! ### Negating polarity bits in the encoding -/

-- A scan state inside the payload of a clause: the position of the current literal (from `0`,
-- stopping at `3`), whether the next bit is a payload bit of the literal's frame, and the last
-- payload bit read and not yet written. Writing each payload bit one bit late lets the scan negate
-- the last bit of the frame.
private abbrev LitState := Fin 4 × Bool × Option Bool

private def litStep (s : List Bool) : LitState → Bool → LitState × List Bool
  | (i, true, q), b => ((i, false, some b), q.elim [] fun c => [true, c])
  | (i, false, q), true => ((i, true, q), [])
  | (i, false, q), false =>
    ((bump i, false, none), q.elim [false] fun c => [true, xor (s.getD i false) c, false])

private theorem litStep_frame (s : List Bool) (i : Fin 4) (q : Option Bool)
    (p r : List Bool) :
    scan (litStep s) (fun _ => []) (i, false, q) (delimit p ++ r) =
      delimit ((q.toList ++ p).modifyLast (xor (s.getD i false))) ++
        scan (litStep s) (fun _ => []) (bump i, false, none) r := by
  induction p generalizing q with
  | nil =>
    cases q with
    | none => rfl
    | some c =>
      rw [show (some c).toList ++ [] = [] ++ [c] from rfl, List.modifyLast_concat]
      rfl
  | cons b p ih =>
    cases q with
    | none => simpa [scan, litStep, delimit] using ih (some b)
    | some c =>
      rw [show (some c).toList ++ b :: p = [c] ++ b :: p from rfl,
        List.modifyLast_append_of_right_ne_nil _ _ _ (List.cons_ne_nil _ _)]
      simpa [scan, litStep, delimit] using ih (some b)

-- Negate the polarity bits of a list of raw literals as `flipClause` negates literals: the last
-- bit of each payload, at the positions `j` with `s[j]` true.
private def flipRaw (s : List Bool) : Fin 4 → List (List Bool) → List (List Bool)
  | _, [] => []
  | i, p :: ps => p.modifyLast (xor (s.getD i false)) :: flipRaw s (bump i) ps

private theorem litStep_frames (s : List Bool) (i : Fin 4) (ps : List (List Bool)) :
    scan (litStep s) (fun _ => []) (i, false, none) (ps.map delimit).flatten =
      ((flipRaw s i ps).map delimit).flatten := by
  induction ps generalizing i with
  | nil => rfl
  | cons p ps ih => simp [flipRaw, litStep_frame, ih]

-- One copy of a formula: the scan inside the frame of every clause.
private def pass (s : List Bool) : List Bool → List Bool :=
  frameMap (litStep s) (fun _ => []) (0, false, none)

-- The encoded formula of the MINIMUM ONES 3-SAT instance: one copy per sign pattern.
private def passes (v : List Bool) : List Bool := signs.flatMap fun s => pass s v

/-! ### Decoding the copies -/

private theorem decode_frames {α : Type} [BitstringEncoding α] (ps : List (List Bool)) :
    bitDecode (α := List α) (ps.map delimit).flatten = ps.mapM bitDecode := by
  change (undelimitBlocks _).bind _ = _
  rw [undelimitBlocks_flatten_delimit]
  rfl

private theorem decode_frames_append {α : Type} [BitstringEncoding α] (ps : List (List Bool))
    (r : List Bool) :
    bitDecode (α := List α) ((ps.map delimit).flatten ++ r) =
      (ps.mapM bitDecode).bind fun as => (bitDecode (α := List α) r).map (as ++ ·) := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    rw [List.map_cons, List.flatten_cons, List.append_assoc, decode_list_delimit, ih,
      List.mapM_cons]
    cases bitDecode (α := α) p <;> cases ps.mapM (bitDecode (α := α)) <;>
      cases bitDecode (α := List α) r <;> rfl

private theorem frames_of_decode {α : Type} [BitstringEncoding α] {x : List Bool}
    {as : List α} (h : bitDecode (α := List α) x = some as) :
    ∃ ps : List (List Bool), x = (ps.map delimit).flatten ∧ ps.mapM bitDecode = some as := by
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some as at h
  obtain ⟨ps, hp, hm⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨ps, blocks_decode_sound hp, hm⟩

private theorem decode_pair_of {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {p r : List Bool} {a : α} {b : β} (hp : bitDecode p = some a) (hr : bitDecode r = some b) :
    bitDecode (α := α × β) (delimit p ++ r) = some (a, b) := by
  change (match undelimit (delimit p ++ r) with
    | none => none
    | some (p, r) => match bitDecode (α := α) p, bitDecode (α := β) r with
      | some a, some b => some (a, b)
      | _, _ => none) = _
  simp [hp, hr]

private theorem decode_modifyLast {f : Bool} {p : List Bool} {l : ℕ × Bool}
    (h : bitDecode (α := ℕ × Bool) p = some l) :
    bitDecode (α := ℕ × Bool) (p.modifyLast (xor f)) = some (l.1, xor f l.2) := by
  obtain ⟨x, b⟩ := l
  obtain ⟨u, r, rfl, hu, hr⟩ := decoded_pair_parts h
  rw [bool_eq_of_decode hr, List.modifyLast_concat]
  exact decode_pair_of hu rfl

private theorem mapM_map_of {α β : Type} {f : α → Option β} {g : α → α} {F : β → β}
    (hg : ∀ a b, f a = some b → f (g a) = some (F b)) {as : List α} {bs : List β}
    (h : as.mapM f = some bs) : (as.map g).mapM f = some (bs.map F) := by
  rw [List.mapM_eq_some_iff_forall₂] at h ⊢
  rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  exact h.imp fun a b => hg a b

private theorem decode_flipRaw (s : List Bool) {i : Fin 4} {ps : List (List Bool)}
    {c : CNFClause} (h : ps.mapM (bitDecode (α := ℕ × Bool)) = some c) :
    (flipRaw s i ps).mapM (bitDecode (α := ℕ × Bool)) = some (flipClause s i c) := by
  rw [List.mapM_eq_some_iff_forall₂] at h ⊢
  induction h generalizing i with
  | nil => exact List.Forall₂.nil
  | cons hd _ ih => exact List.Forall₂.cons (decode_modifyLast hd) ih

private theorem decode_scan (s : List Bool) {p : List Bool} {c : CNFClause}
    (h : bitDecode (α := CNFClause) p = some c) :
    bitDecode (α := CNFClause) (scan (litStep s) (fun _ => []) (0, false, none) p) =
      some (flipClause s 0 c) := by
  obtain ⟨ps, rfl, hps⟩ := frames_of_decode h
  rw [litStep_frames, decode_frames]
  exact decode_flipRaw s hps

private theorem decode_passes {v : List Bool} {φ : CNF} (h : bitDecode (α := CNF) v = some φ) :
    bitDecode (α := CNF) (passes v) = some (gadget φ) := by
  obtain ⟨cs, rfl, hcs⟩ := frames_of_decode h
  have hm (ss : List (List Bool)) :
      bitDecode (α := CNF) (ss.flatMap fun s => pass s (cs.map delimit).flatten) =
        some (ss.flatMap fun s => φ.map (flipClause s 0)) := by
    induction ss with
    | nil => rfl
    | cons s ss ih =>
      have hs := mapM_map_of (g := scan (litStep s) (fun _ => []) (0, false, none))
        (fun _ _ hc => decode_scan s hc) hcs
      have hp : pass s (cs.map delimit).flatten =
          ((cs.map (scan (litStep s) (fun _ => []) (0, false, none))).map delimit).flatten := by
        rw [pass, frameMap_frames, List.map_map]
        rfl
      rw [List.flatMap_cons, List.flatMap_cons, hp, decode_frames_append, hs, ih]
      rfl
  exact hm signs

/-! ### The reduction -/

-- A decodable instance `(n, φ)` is encoded as `δ(u) v`, where `u` is a binary payload of `n`
-- and `v` encodes `φ`; it goes to `δ(u) δ(w) u` with `w` the copies of `v`, which encodes
-- `(n, gadget φ, n)`. Every other bit string goes to the empty one.
private def reduce (x : List Bool) : List Bool :=
  if (bitDecode (α := OneInThreeSatInstance) x).isSome then
    delimit (firstFrame x) ++ (delimit (passes (afterFrame x)) ++ firstFrame x)
  else []

private theorem polyPasses (ss : List (List Bool)) :
    IsPolyTime fun v => ss.flatMap fun s => pass s v := by
  induction ss with
  | nil => exact MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst []
  | cons s ss ih => exact polyAppend (polyFrameMap _ _ _) ih

private theorem polyReduce : IsPolyTime reduce := by
  have hid : IsPolyTime fun x : List Bool => x := ⟨Turing.idComputableInPolyTime bitEncode⟩
  have hdec : IsPolyTime fun x => (bitDecode (α := OneInThreeSatInstance) x).isSome :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_list (polyDecodable_list
      (polyDecodable_prod polyDecodable_nat polyDecodable_bool))) _ hid
  exact polyIte hdec (polyPack polyFirstFrame
      (polyPack (polyAfterFrame.comp (polyPasses signs)) polyFirstFrame))
    (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst [])

private theorem reduce_correct (x : List Bool) :
    oneInThreeSatDec x = minOnesThreeSatDec (reduce x) := by
  cases hx : bitDecode (α := OneInThreeSatInstance) x with
  | none =>
    have hr : reduce x = [] := by simp [reduce, hx]
    have hn : minOnesThreeSatDec [] = false := rfl
    simp [oneInThreeSatDec, hx, hr, hn]
  | some i =>
    obtain ⟨n, φ⟩ := i
    obtain ⟨u, v, rfl, hu, hv⟩ := decoded_pair_parts hx
    have hd : bitDecode (α := MinOnesThreeSatInstance) (reduce (delimit u ++ v)) =
        some (n, gadget φ, n) := by
      simp only [reduce, hx, Option.isSome_some, ↓reduceIte, firstFrame_delimit,
        afterFrame_delimit]
      exact decode_pair_of hu (decode_pair_of (decode_passes hv) hu)
    simp only [oneInThreeSatDec, minOnesThreeSatDec, hx, hd]
    rw [decide_eq_decide, wellFormed_gadget]
    exact and_congr_right fun hw => (feasible_gadget hw).symm

/-- **1-IN-3-SAT belongs to NP.** A yes-instance has a polynomially bounded certificate checkable
in polynomial time. -/
public theorem oneInThreeSat_mem_NP :
    oneInThreeSatDec ∈ Cslib.Complexity.NP :=
  mem_NP_of_polyManyOneRed MinOnesThreeSat.minOnesThreeSat_npComplete.1
    ⟨reduce, polyReduce, reduce_correct⟩

end MetaMathlibExt.Complexity.NPComplete.OneInThreeSat
