/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ClosestString.ClauseRows
public import CSLibExt.Complexity.NPComplete.ClosestString.DenseSat
public import CSLibExt.Computability.Complexity.CookLevin.Hardness
public import CSLibExt.Computability.Complexity.CookLevin.SATComplete
public import CSLibExt.Computability.Complexity.DenseSATInNP
public import CSLibExt.Computability.Complexity.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# SAT reduces to CLOSEST STRING

The reduction from dense CNF-SAT builds the instance `csInst` of `DenseSat` with three step
machines (`Rulers`, `StaticRows`, `ClauseRows`), shows that the strings they build are the strings
of `csInst`, and composes with the hardness of dense CNF-SAT for NP (`denseSatDec_npHard`) and the
membership of binary-index CNF-SAT in NP.
-/


@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ClosestString

open Cslib.Complexity.DenseSAT
open MetaMathlibExt ComplexityTheory BitstringEncoding
open Cslib.Complexity.PolynomialEncoding.Fueled
open Cslib.Complexity.PolynomialEncoding.StreamScan

theorem ofFn_add (a b : ℕ) (p : ℕ → Bool × Bool) :
    ofFn (a + b) p = ofFn a p ++ ofFn b (fun i => p (a + i)) := by
  induction b with
  | zero => simp [ofFn_zero]
  | succ b ih => rw [← add_assoc, ofFn_succ, ofFn_succ, ih, List.append_assoc]

theorem ofFn_const (m : ℕ) (q : Bool × Bool) :
    ofFn m (fun _ => q) = (List.replicate m q).flatMap pairBits := by
  induction m with
  | zero => rfl
  | succ m ih => rw [ofFn_succ, ih, List.replicate_succ']; simp

theorem ofFn_zero_pair (m : ℕ) :
    ofFn m (fun _ => (false, false)) = List.replicate (2 * m) false := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [ofFn_succ, ih, show 2 * (m + 1) = 2 * m + 2 by ring, List.replicate_add]
    simp [pairBits]

theorem ofFn_one_pair (m : ℕ) : ofFn m (fun _ => (true, true)) = List.replicate (2 * m) true := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [ofFn_succ, ih, show 2 * (m + 1) = 2 * m + 2 by ring, List.replicate_add]
    simp [pairBits]

theorem prow_eq (m τ : ℕ) (hτ : τ < m) (q : Bool × Bool) :
    prow m τ q =
      List.replicate (2 * τ) false ++ pairBits q ++ List.replicate (2 * (m - 1 - τ)) false := by
  unfold prow
  obtain ⟨d, rfl⟩ : ∃ d, m = τ + 1 + d := ⟨m - τ - 1, by omega⟩
  rw [ofFn_add, ofFn_add]
  have h1 : ofFn τ (fun i => if i = τ then q else (false, false)) =
      List.replicate (2 * τ) false := by
    rw [← ofFn_zero_pair]
    exact ofFn_congr τ (fun i hi => by simp [show i ≠ τ by omega])
  have h2 : ofFn 1 (fun i => if τ + i = τ then q else (false, false)) = pairBits q := by
    simp [ofFn_succ, ofFn_zero]
  have h3 : ofFn d (fun i => if τ + 1 + i = τ then q else (false, false)) =
      List.replicate (2 * d) false := by
    rw [← ofFn_zero_pair]
    exact ofFn_congr d (fun i hi => by simp [show τ + 1 + i ≠ τ by omega])
  simp only [h1, h2, h3, show τ + 1 + d - 1 - τ = d by omega]

/-- The pair of the clause string at pair index `i`, without the tail.

Source: derived here. -/
def sp (C : Clause) (i : ℕ) : Bool × Bool := slotPair (C.getD (i / 2) none) (i % 2)

theorem slotBits_eq (s : Option Bool) :
    slotBits s = pairBits (slotPair s 0) ++ pairBits (slotPair s 1) := by
  rcases s with _ | _ | _ <;> rfl

theorem ofFn_sp (C : Clause) (B : ℕ) :
    ofFn (2 * B) (sp C) = (List.range B).flatMap (fun j => slotBits (C.getD j none)) := by
  induction B with
  | zero => rfl
  | succ B ih =>
    rw [show 2 * (B + 1) = 2 * B + 1 + 1 by ring, ofFn_succ, ofFn_succ, ih, List.range_succ,
      List.flatMap_append]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
    rw [slotBits_eq]
    simp [sp, show 2 * B / 2 = B by omega, show (2 * B + 1) / 2 = B by omega,
      show (2 * B) % 2 = 0 by omega, show (2 * B + 1) % 2 = 1 by omega]

theorem crow_eq (B : ℕ) (C : Clause) :
    crow B C = (List.range B).flatMap (fun j => slotBits (C.getD j none)) ++
      [false, false, false, true] := by
  unfold crow
  rw [show 2 * B + 2 = 2 * B + 1 + 1 by ring, ofFn_succ, ofFn_succ, ← ofFn_sp,
    ofFn_congr (2 * B) (r := sp C) (fun i hi => by simp [cfun, sp, hi])]
  simp [cfun, pairBits]

theorem flatBits_range (C : Clause) :
    (List.range C.length).flatMap (fun j => slotBits (C.getD j none)) = flatBits C := by
  induction C with
  | nil => rfl
  | cons a C ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    rw [ih]
    rfl

theorem flat_range (C : Clause) (d : ℕ) :
    (List.range (C.length + d)).flatMap (fun j => slotBits (C.getD j none)) =
      flatBits C ++ List.replicate (4 * d) false := by
  induction d with
  | zero => simpa using flatBits_range C
  | succ d ih =>
    rw [← add_assoc, List.range_succ, List.flatMap_append, ih]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [List.getD_eq_default _ _ (by omega : C.length ≤ C.length + d),
      show 4 * (d + 1) = 4 * d + 4 by ring, List.replicate_add]
    simp [slotBits, List.append_assoc]

/-- The string that the clause machine builds for a clause of at most `B` slots is the string
`crow B C` of the instance.

Source: derived here. -/
theorem rowOf_eq_crow (B : ℕ) (C : Clause) (h : C.length ≤ B) : rowOf B C = crow B C := by
  rw [crow_eq, rowOf]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [flat_range]
  simp

/-- A clause read from the bits of a formula has at most as many slots as there are bits.

Source: derived here. -/
theorem decodeAux_length_le : ∀ (n : ℕ) (w : List Bool) (cur : Clause), w.length ≤ n →
    ∀ C ∈ decodeAux w cur, C.length ≤ w.length + cur.length := by
  intro n
  induction n with
  | zero =>
    intro w cur hw C hC
    have : w = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    simp [decodeAux] at hC
  | succ n ih =>
    intro w cur hw C hC
    rcases w with _ | ⟨a, _ | ⟨b, r⟩⟩
    · simp [decodeAux] at hC
    · simp [decodeAux] at hC
    · cases a <;> cases b
      · simp only [decodeAux, List.mem_cons] at hC
        rcases hC with rfl | hC
        · simp
        · have := ih r [] (by simp at hw; omega) C hC
          simp at this ⊢; omega
      · simp only [decodeAux] at hC
        have := ih r (none :: cur) (by simp at hw; omega) C hC
        simp at this ⊢; omega
      · simp only [decodeAux] at hC
        have := ih r (some true :: cur) (by simp at hw; omega) C hC
        simp at this ⊢; omega
      · simp only [decodeAux] at hC
        have := ih r (some false :: cur) (by simp at hw; omega) C hC
        simp at this ⊢; omega

theorem filter_odd_range (B : ℕ) :
    (List.range (2 * B + 2)).filter (fun τ => τ % 2 = 1) =
      (List.range (B + 1)).map (fun j => 2 * j + 1) := by
  induction B with
  | zero => decide
  | succ B ih =>
    rw [show 2 * (B + 1) + 2 = 2 * B + 2 + 1 + 1 by ring, List.range_succ, List.range_succ,
      List.filter_append, List.filter_append, ih, List.range_succ (n := B + 1), List.map_append]
    simp [show (2 * B + 2) % 2 = 0 by omega, show (2 * B + 2 + 1) % 2 = 1 by omega]
    ring

/-- The strings of the instance that the machines build.

Source: derived here. -/
def rowsMach (B : ℕ) (w : List Bool) : List (List Bool) :=
  [List.replicate (4 * B + 4) false, List.replicate (4 * B + 4) true] ++
    (List.range (2 * B + 2)).map (rowE (4 * B + 2)) ++
    ((List.range (2 * B + 2)).filter (fun τ => τ % 2 = 1)).map (rowU (4 * B + 2)) ++
    (decodeAux w []).map (rowOf B)

/-- The instance that the machines build for a dense formula.

Source: derived here. -/
def csInstOf (w : List Bool) : ClosestStringInstance :=
  (rowsMach w.length w, 2 * w.length + 2)

/-- The instance built by the machines is the instance `csInst` of the formula decoded from `w`.

Source: derived here. -/
theorem csInstOf_eq (w : List Bool) : csInstOf w = csInst w.length (decodeCNF w) := by
  set B := w.length with hB
  unfold csInstOf csInst rowsMach csRows
  refine Prod.ext ?_ rfl
  show _ = _
  simp only []
  have hz : ofFn (2 * B + 2) (fun _ => (false, false)) = List.replicate (4 * B + 4) false := by
    rw [ofFn_zero_pair]; congr 1; ring
  have ho : ofFn (2 * B + 2) (fun _ => (true, true)) = List.replicate (4 * B + 4) true := by
    rw [ofFn_one_pair]; congr 1; ring
  have he : (List.range (2 * B + 2)).map (rowE (4 * B + 2)) =
      (List.range (2 * B + 2)).map (fun τ => prow (2 * B + 2) τ (true, true)) := by
    apply List.map_congr_left
    intro τ hτ
    have hτ' : τ < 2 * B + 2 := List.mem_range.mp hτ
    rw [prow_eq _ _ hτ', rowE]
    simp only [pairBits]
    congr 2
    omega
  have hu : ((List.range (2 * B + 2)).filter (fun τ => τ % 2 = 1)).map (rowU (4 * B + 2)) =
      (List.range (B + 1)).map (fun j => prow (2 * B + 2) (2 * j + 1) (true, false)) := by
    rw [filter_odd_range, List.map_map]
    apply List.map_congr_left
    intro j hj
    have hj' : j < B + 1 := List.mem_range.mp hj
    rw [Function.comp_apply, prow_eq _ _ (by omega), rowU]
    simp only [pairBits]
    congr 2
    omega
  have hc : (decodeAux w []).map (rowOf B) = (decodeCNF w).map (crow B) := by
    apply List.map_congr_left
    intro C hC
    apply rowOf_eq_crow
    have := decodeAux_length_le w.length w [] le_rfl C hC
    simpa using this
  rw [hz, ho, he, hu, hc]

/-- The first stage of the reduction: the strings with ones at one pair, built by the machines.

Source: derived here. -/
def stage2 (w : List Bool) : St2 :=
  ⟨[], List.replicate (2 * (2 * w.length + 2)) false, [], false, 2 * w.length + 2,
    (List.range (2 * w.length + 2)).map (rowE (4 * w.length + 2)),
    ((List.range (2 * w.length + 2)).filter (fun τ => τ % 2 = 1)).map (rowU (4 * w.length + 2)),
    w, List.replicate (4 * w.length) false, List.replicate (4 * w.length) true⟩

theorem isPolyTime_stage2' : IsPolyTime stage2 := isPolyTime_stage2

/-- The instance of the reduction is computable in polynomial time from the bits of the formula.

Source: derived here. -/
theorem isPolyTime_csInstOf : IsPolyTime csInstOf := by
  obtain ⟨q, hq⟩ := tick3_orbit
  have h := isPolyTime_fueled (init := init3) rep_init3.isPolyTime rep_tick3.isPolyTime q hq
    (out := out3) rep_out3.isPolyTime
  have h2 := isPolyTime_stage2'.comp h
  convert h2 using 1
  funext w
  simp only [Function.comp_apply]
  have hinit : init3 (stage2 w) = ⟨w, [], List.replicate (4 * w.length) false, [], [],
      (stage2 w).outE, (stage2 w).outU, (stage2 w).cnt, List.replicate (4 * w.length) false,
      List.replicate (4 * w.length) true⟩ := rfl
  generalize hN : (bitEncode (init3 (stage2 w))).length + 1 = n
  have hn : w.length ≤ n := by
    have h1 := length_init3_ge (stage2 w)
    have h2 : (stage2 w).w = w := rfl
    rw [h2] at h1
    omega
  obtain ⟨b', p1, p2, c', hrun⟩ := run3 w.length w.length w le_rfl [] [] (stage2 w).outE
    (stage2 w).outU (stage2 w).cnt (List.replicate (4 * w.length) false)
    (List.replicate (4 * w.length) true) (by simp) n hn
  simp only [List.length_nil, Nat.mul_zero, List.replicate_zero, Nat.sub_zero, flatBits,
    List.flatMap_nil] at hrun
  rw [hinit, hrun]
  simp only [out3, csInstOf, rowsMach, List.nil_append, List.reverse_nil]
  refine Prod.ext ?_ rfl
  show _ = _
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  have e : List.replicate (4 * w.length) false ++ [false, false, false, false] =
      List.replicate (4 * w.length + 4) false := by
    rw [List.replicate_add]; rfl
  have e' : List.replicate (4 * w.length) true ++ [true, true, true, true] =
      List.replicate (4 * w.length + 4) true := by
    rw [List.replicate_add]; rfl
  rw [e, e']
  rfl

/-- Framing every bit of a bit string: the encoding of a list of bits.

Source: derived here. -/
def frameBits : List Bool → List Bool :=
  scan (fun (_ : Unit) b => ((), [true, b, false])) (fun _ => []) ()

theorem frameBits_eq (l : List Bool) : frameBits l = bitEncode l := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [bitEncode_cons, bitEncode_bool]
    simp only [frameBits, scan] at ih ⊢
    rw [ih]
    simp [delimit]

theorem rep_bitEncode {α : Type} [BitstringEncoding α] : Rep (fun a : α => bitEncode a) :=
  ⟨frameBits, polyScan _ _ _, fun _ => frameBits_eq _⟩

theorem isPolyTime_reduce : IsPolyTime (fun w : List Bool => bitEncode (csInstOf w)) :=
  isPolyTime_csInstOf.comp rep_bitEncode.isPolyTime

open Classical in
theorem closestStringDec_bitEncode (i : ClosestStringInstance) :
    closestStringDec (bitEncode i) = decide (WellFormed i ∧ ClosestStringFeasible i) := by
  simp [closestStringDec, bitDecode_bitEncode]

/-- **Dense CNF-SAT reduces to CLOSEST STRING.**

Source: derived here. -/
theorem denseSat_polyManyOneRed_closestString :
    Cslib.Complexity.PolyManyOneRed denseSatDec closestStringDec := by
  refine ⟨fun w => bitEncode (csInstOf w), isPolyTime_reduce, fun w => ?_⟩
  classical
  rw [closestStringDec_bitEncode, csInstOf_eq, Bool.eq_iff_iff]
  simp only [denseSatDec, decide_eq_true_eq]
  have hφ : ∀ C ∈ decodeCNF w, C.length ≤ w.length := by
    intro C hC
    have := decodeAux_length_le w.length w [] le_rfl C hC
    simpa using this
  rw [and_iff_right (wellFormed_csInst _ _), feasible_csInst_iff _ _ hφ]
  rfl

/-- **SAT reduces to CLOSEST STRING.** The reduction is polynomial-time and preserves the decision
on every bit string.

For the underlying NP-hardness result: J. K. Lanctot et al., "Distinguishing string selection
problems" (2003); M. Frances and A. Litman, "On covering problems of codes" (1997). -/
theorem satDec_polyManyOneRed_closestString :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec closestStringDec :=
  Cslib.Complexity.PolyManyOneRed.trans
    (Cslib.Complexity.CookLevin.Hardness.denseSatDec_npHard _
      MetaMathlibExt.cook_levin_SAT_np_complete.1)
    denseSat_polyManyOneRed_closestString

end MetaMathlibExt.Complexity.NPComplete.ClosestString
