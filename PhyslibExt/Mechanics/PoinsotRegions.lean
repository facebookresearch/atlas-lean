/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.Mechanics.PoinsotEnergy
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The four complementary regions of the momentum sphere

## i. Overview

Interpolate the squares of the coordinates between a point and its signed principal
axis. Both squared momentum and energy are linear in those squares. The resulting path
stays on the sphere and on the same side of the critical energy. Conversely, neither
the side of the critical energy nor the sign of the selected coordinate can change
on a connected subset of the complement.

## ii. Key results

`complementary_regions` identifies the four connected components and their signed
principal-axis equilibria, proves relative openness and gives the disjoint partition.

## iii. References

The argument is derived here from `Mechanics.Poinsot.region` and the principal-axis
form of the momentum energy in `PhyslibExt.Mechanics.PoinsotPolhode`.
-/

@[expose] public section

namespace Mechanics.Poinsot

open Set
open scoped Matrix

variable {J L : Fin 3 → ℝ} {a b c r : ℝ} {i s : Fin 2}

private noncomputable def gap (J : Fin 3 → ℝ) (r : ℝ) (i : Fin 2) (L : Fin 3 → ℝ) :=
  sign i * (momentumEnergy J L - r ^ 2 / (2 * J 1))

private lemma signSq (s : Fin 2) : sign s ^ 2 = 1 := by
  fin_cases s <;> norm_num [sign]

private lemma signNe (s : Fin 2) : sign s ≠ 0 := by
  fin_cases s <;> norm_num [sign]

private lemma inRegion : L ∈ region J r i s ↔
    L ∈ momentumSphere r ∧ 0 < sign s * L (axis i) ∧ 0 < gap J r i L := by
  unfold region
  rw [Set.mem_ofPred_eq]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  fin_cases i <;> simp [gap, sign, sub_pos]

private lemma outside : L ∈ momentumSphere r \ momentumPolhode J r (r ^ 2 / (2 * J 1)) ↔
    L ∈ momentumSphere r ∧ momentumEnergy J L ≠ r ^ 2 / (2 * J 1) := by
  have he : L ∈ energyEllipsoid J (r ^ 2 / (2 * J 1)) ↔
      momentumEnergy J L = r ^ 2 / (2 * J 1) := by
    unfold momentumEnergy energyEllipsoid
    rw [Set.mem_ofPred_eq, div_eq_iff (by norm_num : (2 : ℝ) ≠ 0), mul_comm _ 2]
  rw [momentumPolhode, Set.mem_sdiff, Set.mem_inter_iff, he]
  exact ⟨fun h => ⟨h.1, fun e => h.2 ⟨h.1, e⟩⟩, fun h => ⟨h.1, fun e => h.2 e.2⟩⟩

private lemma away (h : L ∈ region J r i s) :
    L ∈ momentumSphere r \ momentumPolhode J r (r ^ 2 / (2 * J 1)) := by
  obtain ⟨hs, _, hg⟩ := inRegion.mp h
  refine outside.mpr ⟨hs, ?_⟩
  intro eq
  simp [gap, eq] at hg

private lemma nonzeroAxis (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (hs : L ∈ momentumSphere r) (hg : 0 < gap ![a, b, c] r i L) : L (axis i) ≠ 0 := by
  have h : L 0 ^ 2 + L 1 ^ 2 + L 2 ^ 2 = r ^ 2 := by
    change L ⬝ᵥ L = r ^ 2 at hs
    rw [Matrix.vec3_dotProduct] at hs
    linarith only [hs]
  have id : 2 * (momentumEnergy ![a, b, c] L - r ^ 2 / (2 * b)) =
      (1 / a - 1 / b) * L 0 ^ 2 - (1 / b - 1 / c) * L 2 ^ 2 := by
    rw [← h, momentumEnergy, Fin.sum_univ_three]
    change 2 * ((L 0 ^ 2 / a + L 1 ^ 2 / b + L 2 ^ 2 / c) / 2 -
      (L 0 ^ 2 + L 1 ^ 2 + L 2 ^ 2) / (2 * b)) = _
    ring
  have A := sub_pos.mpr (one_div_lt_one_div_of_lt ha hab)
  have B := sub_pos.mpr (one_div_lt_one_div_of_lt (ha.trans hab) hbc)
  intro e
  fin_cases i
  · change L 0 = 0 at e
    change 0 < 1 * (momentumEnergy ![a, b, c] L - r ^ 2 / (2 * b)) at hg
    rw [e] at id
    linarith only [hg, id, mul_nonneg B.le (sq_nonneg (L 2))]
  · change L 2 = 0 at e
    change 0 < -1 * (momentumEnergy ![a, b, c] L - r ^ 2 / (2 * b)) at hg
    rw [e] at id
    linarith only [hg, id, mul_nonneg A.le (sq_nonneg (L 0))]

private lemma axisMem (ha : 0 < a) (hab : a < b) (hbc : b < c) (hr : 0 < r)
    (i s : Fin 2) : axisPoint r i s ∈ region ![a, b, c] r i s := by
  have sq : (sign s * r) ^ 2 = r ^ 2 := by rw [mul_pow, signSq, one_mul]
  have e : momentumEnergy ![a, b, c] (axisPoint r i s) =
      r ^ 2 / (2 * ![a, b, c] (axis i)) := by
    unfold momentumEnergy
    have sum : ∑ j, axisPoint r i s j ^ 2 / ![a, b, c] j =
        r ^ 2 / ![a, b, c] (axis i) := by
      rw [Finset.sum_eq_single (axis i)]
      · simp only [axisPoint, Pi.single_eq_same, sq]
      · intro j _ ne
        simp [axisPoint, ne]
      · simp
    rw [sum, div_div, mul_comm _ 2]
  refine ⟨?_, ?_, ?_⟩
  · change axisPoint r i s ⬝ᵥ axisPoint r i s = r ^ 2
    simpa only [axisPoint, dotProduct_single, Pi.single_eq_same, pow_two] using sq
  · rw [axisPoint, Pi.single_eq_same, ← mul_assoc, ← pow_two, signSq, one_mul]
    exact hr
  · rw [e]
    fin_cases i
    · exact div_lt_div_of_pos_left (sq_pos_of_pos hr) (by positivity : 0 < 2 * a)
        (by linarith : 2 * a < 2 * b)
    · exact div_lt_div_of_pos_left (sq_pos_of_pos hr) (by linarith : 0 < 2 * b)
        (by linarith : 2 * b < 2 * c)

private lemma axisZero (J : Fin 3 → ℝ) (r : ℝ) (i s : Fin 2) :
    momentumField J (axisPoint r i s) = 0 := by
  funext j
  fin_cases i <;> fin_cases j <;>
    simp [momentumField, axisPoint, axis, Pi.single_apply, cross_apply]

-- Only the chosen axial coordinate needs a square root with a fixed sign.
private noncomputable def joinAxis (L : Fin 3 → ℝ) (r : ℝ) (i s : Fin 2) (t : ℝ)
    (j : Fin 3) :=
  if j = axis i then sign s * Real.sqrt ((1 - t) * r ^ 2 + t * L j ^ 2)
  else Real.sqrt t * L j

private lemma weighted (L : Fin 3 → ℝ) (r : ℝ) (i s : Fin 2) {t : ℝ} (ht : t ∈ Icc 0 1)
    (w : Fin 3 → ℝ) :
    ∑ j, joinAxis L r i s t j ^ 2 * w j =
      (1 - t) * (∑ j, axisPoint r i s j ^ 2 * w j) + t * (∑ j, L j ^ 2 * w j) := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases e : j = axis i
  · have hn := add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) (sq_nonneg r))
      (mul_nonneg ht.1 (sq_nonneg (L j)))
    simp only [joinAxis, ite_eq_left e, axisPoint, Pi.single_apply, mul_pow, signSq,
      Real.sq_sqrt hn]
    ring
  · simp only [joinAxis, ite_eq_right e, axisPoint, Pi.single_apply, mul_pow, Real.sq_sqrt ht.1]
    ring

private lemma joinMem (hr : 0 < r) (hp : axisPoint r i s ∈ region J r i s)
    (hL : L ∈ region J r i s) {t : ℝ} (ht : t ∈ Icc 0 1) :
    joinAxis L r i s t ∈ region J r i s := by
  obtain ⟨ps, _, pe⟩ := inRegion.mp hp
  obtain ⟨ls, lx, le⟩ := inRegion.mp hL
  have blend {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : 0 < (1 - t) * x + t * y := by
    rcases ht.1.eq_or_lt with e | h
    · rw [← e]; simpa using hx
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) hx.le) (mul_pos h hy)
  refine inRegion.mpr ⟨?_, ?_, ?_⟩
  · have w := weighted L r i s ht (fun _ => 1)
    simp only [mul_one, pow_two] at w
    change axisPoint r i s ⬝ᵥ axisPoint r i s = r ^ 2 at ps
    change L ⬝ᵥ L = r ^ 2 at ls
    change joinAxis L r i s t ⬝ᵥ joinAxis L r i s t = r ^ 2
    unfold dotProduct at ps ls ⊢
    rw [w, ps, ls]
    ring
  · rw [joinAxis, ite_eq_left rfl, ← mul_assoc, ← pow_two, signSq, one_mul]
    exact Real.sqrt_pos.mpr (blend (sq_pos_of_pos hr) (sq_pos_of_ne_zero
      (right_ne_zero_of_mul lx.ne')))
  · have eq : gap J r i (joinAxis L r i s t) =
        (1 - t) * gap J r i (axisPoint r i s) + t * gap J r i L := by
      unfold gap momentumEnergy
      simp only [div_eq_mul_inv]
      rw [weighted L r i s ht (fun j => (J j)⁻¹)]
      ring
    exact (blend pe le).trans_eq eq.symm

private lemma joined (hr : 0 < r) (hp : axisPoint r i s ∈ region J r i s)
    (hL : L ∈ region J r i s) :
    ∃ U ⊆ region J r i s, axisPoint r i s ∈ U ∧ L ∈ U ∧ IsPreconnected U := by
  have hc : Continuous (joinAxis L r i s) := by
    apply continuous_pi
    intro j
    by_cases e : j = axis i
    · simp only [joinAxis, ite_eq_left e]
      fun_prop
    · simp only [joinAxis, ite_eq_right e]
      fun_prop
  refine ⟨joinAxis L r i s '' Icc 0 1, ?_, ?_, ?_, isPreconnected_Icc.image _ hc.continuousOn⟩
  · rintro _ ⟨t, ht, rfl⟩
    exact joinMem hr hp hL ht
  · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
    funext j
    simp [joinAxis, axisPoint, Pi.single_apply, Real.sqrt_sq hr.le]
  · refine ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩
    funext j
    by_cases e : j = axis i
    · subst j
      have h := (inRegion.mp hL).2.1
      have eq : Real.sqrt (L (axis i) ^ 2) = sign s * L (axis i) := by
        rw [← Real.sqrt_sq h.le, mul_pow, signSq, one_mul]
      simp only [joinAxis, ite_true, sub_self, zero_mul, one_mul, zero_add, eq,
        ← mul_assoc, ← pow_two, signSq]
    · simp [joinAxis, e]

private lemma connected (hr : 0 < r) (hp : axisPoint r i s ∈ region J r i s) :
    IsConnected (region J r i s) := by
  refine ⟨⟨_, hp⟩, isPreconnected_of_forall_pair ?_⟩
  intro L hL M hM
  obtain ⟨A, hA, pA, lA, cA⟩ := joined hr hp hL
  obtain ⟨B, hB, pB, mB, cB⟩ := joined hr hp hM
  exact ⟨A ∪ B, union_subset hA hB, Or.inl lA, Or.inr mB,
    IsPreconnected.union _ pA pB cA cB⟩

private lemma continuousGap (J : Fin 3 → ℝ) (r : ℝ) (i : Fin 2) : Continuous (gap J r i) := by
  unfold gap momentumEnergy
  simp only [Fin.sum_univ_three]
  fun_prop

private lemma relativelyOpen (J : Fin 3 → ℝ) (r : ℝ) (i s : Fin 2) :
    IsOpen ((Subtype.val : momentumSphere r → Fin 3 → ℝ) ⁻¹' region J r i s) := by
  have eq : (Subtype.val : momentumSphere r → Fin 3 → ℝ) ⁻¹' region J r i s =
      {L : momentumSphere r | 0 < sign s * L.val (axis i)} ∩
      {L : momentumSphere r | 0 < gap J r i L.val} := by
    ext L
    rw [mem_preimage, inRegion, and_iff_right L.property]
    rfl
  rw [eq]
  exact (isOpen_lt continuous_const (continuous_const.mul
    ((continuous_apply (axis i)).comp continuous_subtype_val))).inter
    (isOpen_lt continuous_const ((continuousGap J r i).comp continuous_subtype_val))

private lemma staysPositive {S : Set (Fin 3 → ℝ)} {f : (Fin 3 → ℝ) → ℝ}
    (hs : IsPreconnected S) (hf : Continuous f) (ne : ∀ M ∈ S, f M ≠ 0)
    (hL : L ∈ S) (pos : 0 < f L) (M : Fin 3 → ℝ) (hM : M ∈ S) : 0 < f M := by
  by_contra! h
  obtain ⟨X, hX, e⟩ := hs.intermediate_value hM hL hf.continuousOn
    (show (0 : ℝ) ∈ Icc _ _ from ⟨h, pos.le⟩)
  exact ne X hX e

private lemma componentEq (ha : 0 < a) (hab : a < b) (hbc : b < c) (hr : 0 < r)
    (hL : L ∈ region ![a, b, c] r i s) :
    connectedComponentIn (momentumSphere r \ momentumPolhode ![a, b, c] r (r ^ 2 / (2 * b))) L =
      region ![a, b, c] r i s := by
  let J := ![a, b, c]
  let S := momentumSphere r \ momentumPolhode J r (r ^ 2 / (2 * J 1))
  let C := connectedComponentIn S L
  have hC : IsPreconnected C := isPreconnected_connectedComponentIn
  have sub : C ⊆ S := connectedComponentIn_subset S L
  have mem : L ∈ C := mem_connectedComponentIn (away hL)
  have ne (M : Fin 3 → ℝ) (hM : M ∈ C) : gap J r i M ≠ 0 :=
    mul_ne_zero (signNe i) (sub_ne_zero.mpr (outside.mp (sub hM)).2)
  have side := staysPositive hC (continuousGap J r i) ne mem (inRegion.mp hL).2.2
  have fixed (M : Fin 3 → ℝ) (hM : M ∈ C) : sign s * M (axis i) ≠ 0 :=
    mul_ne_zero (signNe s) (nonzeroAxis ha hab hbc (sub hM).1 (side M hM))
  have dir := staysPositive hC (f := fun M => sign s * M (axis i))
    (continuous_const.mul (continuous_apply _)) fixed mem (inRegion.mp hL).2.1
  exact Set.Subset.antisymm (fun M hM => inRegion.mpr ⟨(sub hM).1, dir M hM, side M hM⟩)
    ((connected hr (axisMem ha hab hbc hr i s)).2.subset_connectedComponentIn hL
      (fun _ h => away h))

private lemma chooseSign {x : ℝ} (hx : x ≠ 0) : ∃ s, 0 < sign s * x := by
  rcases lt_or_gt_of_ne hx with h | h
  · exact ⟨1, by simpa [sign] using h⟩
  · exact ⟨0, by simpa [sign] using h⟩

private lemma sameSign {x : ℝ} {i j : Fin 2} (h : 0 < sign i * x) (h' : 0 < sign j * x) :
    i = j := by
  fin_cases i <;> fin_cases j <;> first | rfl | (norm_num [sign] at h h'; linarith)

/-- With strictly ordered moments `0 < a < b < c` and `r > 0`, removing the critical
polhode of energy `r²/(2b)` from the momentum sphere leaves four disjoint regions,
one for each signed extreme principal axis. Each contains the indicated stationary
axis point, is relatively open in the sphere and connected, and is exactly the
connected component of each of its points in the complement. -/
theorem complementary_regions (ha : 0 < a) (hab : a < b) (hbc : b < c) (hr : 0 < r) :
    let J := ![a, b, c]
    let P := momentumPolhode J r (r ^ 2 / (2 * b))
    let S := momentumSphere r \ P
    (∀ i s : Fin 2,
      axisPoint r i s ∈ region J r i s ∧
      momentumField J (axisPoint r i s) = 0 ∧
      IsOpen ((Subtype.val : momentumSphere r → Fin 3 → ℝ) ⁻¹' region J r i s) ∧
      IsConnected (region J r i s) ∧
      ∀ L ∈ region J r i s, connectedComponentIn S L = region J r i s) ∧
    (⋃ i : Fin 2, ⋃ s : Fin 2, region J r i s) = S ∧
    ∀ i s j t : Fin 2, (i, s) ≠ (j, t) → Disjoint (region J r i s) (region J r j t) := by
  intro J P S
  refine ⟨?_, ?_, ?_⟩
  · intro i s
    have h := axisMem ha hab hbc hr i s
    exact ⟨h, axisZero J r i s, relativelyOpen J r i s, connected hr h,
      fun _ hL => componentEq ha hab hbc hr hL⟩
  · ext L
    simp only [mem_iUnion]
    constructor
    · rintro ⟨i, s, h⟩
      exact away h
    · intro h
      have hs : L ∈ momentumSphere r ∧ momentumEnergy J L ≠ r ^ 2 / (2 * J 1) := outside.mp h
      obtain ⟨i, hi⟩ := chooseSign (sub_ne_zero.mpr hs.2)
      obtain ⟨s, hsign⟩ := chooseSign (nonzeroAxis ha hab hbc (i := i) hs.1 hi)
      exact ⟨i, s, inRegion.mpr ⟨hs.1, hsign, hi⟩⟩
  · intro i s j t ne
    apply Set.disjoint_left.mpr
    intro L h h'
    obtain ⟨_, x, e⟩ := inRegion.mp h
    obtain ⟨_, y, f⟩ := inRegion.mp h'
    unfold gap at e f
    have hij := sameSign e f
    subst j
    exact ne (Prod.ext rfl (sameSign x y))

end Mechanics.Poinsot
