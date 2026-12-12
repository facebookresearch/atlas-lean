/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Matroid.ChowRing
public import Mathlib.Combinatorics.Matroid.Minor.Contract

/-!
# Submodular functions and the classes `ℓ(c)`

For a matroid `M` on `E`, Adiprasito, Huh and Katz (*Hodge theory for combinatorial
geometries*, Ann. of Math. 188 (2018), Section 1.2) attach to a strictly submodular function `c`
the class `ℓ(c) = ∑_F c_F x_F` of the Chow ring (`ellClass`). This file develops the elementary
theory of these classes.

* `IsSubmodular M c`: the non-strict companion of `IsStrictlySubmodular M c`.
* `ellClass` is linear in `c` (`ellClass_add`, `ellClass_smul`, `ellClass_zero`).
* Modular invariance: the class of the modular function `S ↦ ∑_{j ∈ S ∩ E} m_j` is
  `(∑_{j ∈ E} m_j) α_M` (`ellClass_modular`), so adding a modular function of total weight zero
  does not change `ℓ(c)` (`ellClass_add_modular`). In the language of AHK Section 4.1, the
  piecewise linear functions `∑_F c_F x_F` and `∑_F (c_F + ∑_{j ∈ F} m_j) x_F` differ by the
  restriction of a linear function.
* Closure properties of (strict) submodularity under sums, positive multiples, convex
  combinations and adding modular functions of total weight zero.
* `IsStrictlySubmodular.exists_pos`: every strictly submodular `c` on a finite ground set has the
  same class as a strictly submodular `c'` that is positive on every nonempty proper subset of
  `E`. The proof subtracts the average of greedy vertices of the base polytope of `c`
  (J. Edmonds, *Submodular functions, matroids, and certain polyhedra*, 1970).
* Transport to minors: pulling back along deletion (`IsSubmodular.comp_diff`), and the functions
  on the ground sets of the contraction `M ／ F` and the restriction `M ↾ F` used for the star of
  a flat (`IsStrictlySubmodular.contract`, `IsStrictlySubmodular.restrict`).
-/

@[expose] public section

namespace MathlibExt.Combinatorics.Matroid.Chow

open MvPolynomial
open scoped _root_.Matroid

variable {α : Type*} (M : _root_.Matroid α)

/-- **Submodular function** (the non-strict companion of `IsStrictlySubmodular`). A real function
`c` on sets is submodular for `M` if `c ∅ = 0`, `c E = 0` and
`c(I₁ ∩ I₂) + c(I₁ ∪ I₂) ≤ c(I₁) + c(I₂)` for all subsets `I₁, I₂ ⊆ E`. Its values off the subsets
of `E` are irrelevant. -/
def IsSubmodular (c : Set α → ℝ) : Prop :=
  c ∅ = 0 ∧ c M.E = 0 ∧
    ∀ I₁ I₂ : Set α, I₁ ⊆ M.E → I₂ ⊆ M.E → c (I₁ ∩ I₂) + c (I₁ ∪ I₂) ≤ c I₁ + c I₂

variable {M}

/-! ### Closure properties -/

/-- A strictly submodular function is submodular. -/
theorem IsStrictlySubmodular.isSubmodular {c : Set α → ℝ} (hc : IsStrictlySubmodular M c) :
    IsSubmodular M c := by
  refine ⟨hc.1, hc.2.1, fun I₁ I₂ h₁ h₂ => ?_⟩
  by_cases h12 : I₁ ⊆ I₂
  · rw [Set.inter_eq_left.2 h12, Set.union_eq_right.2 h12]
  by_cases h21 : I₂ ⊆ I₁
  · rw [Set.inter_eq_right.2 h21, Set.union_eq_left.2 h21, add_comm]
  exact (hc.2.2 I₁ I₂ h₁ h₂ h12 h21).le

/-- The zero function is submodular. -/
theorem isSubmodular_zero : IsSubmodular M 0 :=
  ⟨rfl, rfl, fun _ _ _ _ => by simp⟩

/-- The sum of two submodular functions is submodular. -/
theorem IsSubmodular.add {c c' : Set α → ℝ} (hc : IsSubmodular M c) (hc' : IsSubmodular M c') :
    IsSubmodular M (c + c') := by
  refine ⟨by simp [hc.1, hc'.1], by simp [hc.2.1, hc'.2.1], fun I₁ I₂ h₁ h₂ => ?_⟩
  have := hc.2.2 I₁ I₂ h₁ h₂
  have := hc'.2.2 I₁ I₂ h₁ h₂
  simp only [Pi.add_apply]
  linarith

/-- The sum of a strictly submodular function and a submodular function is strictly
submodular. -/
theorem IsStrictlySubmodular.add_isSubmodular {c c' : Set α → ℝ}
    (hc : IsStrictlySubmodular M c) (hc' : IsSubmodular M c') :
    IsStrictlySubmodular M (c + c') := by
  refine ⟨by simp [hc.1, hc'.1], by simp [hc.2.1, hc'.2.1], fun I₁ I₂ h₁ h₂ h12 h21 => ?_⟩
  have := hc.2.2 I₁ I₂ h₁ h₂ h12 h21
  have := hc'.2.2 I₁ I₂ h₁ h₂
  simp only [Pi.add_apply]
  linarith

/-- The sum of a submodular function and a strictly submodular function is strictly
submodular. -/
theorem IsSubmodular.add_isStrictlySubmodular {c c' : Set α → ℝ} (hc : IsSubmodular M c)
    (hc' : IsStrictlySubmodular M c') : IsStrictlySubmodular M (c + c') := by
  rw [add_comm]
  exact hc'.add_isSubmodular hc

/-- The sum of two strictly submodular functions is strictly submodular. -/
theorem IsStrictlySubmodular.add {c c' : Set α → ℝ} (hc : IsStrictlySubmodular M c)
    (hc' : IsStrictlySubmodular M c') : IsStrictlySubmodular M (c + c') :=
  hc.add_isSubmodular hc'.isSubmodular

/-- A nonnegative multiple of a submodular function is submodular. -/
theorem IsSubmodular.smul {c : Set α → ℝ} (hc : IsSubmodular M c) {t : ℝ} (ht : 0 ≤ t) :
    IsSubmodular M (t • c) := by
  refine ⟨by simp [hc.1], by simp [hc.2.1], fun I₁ I₂ h₁ h₂ => ?_⟩
  have := mul_le_mul_of_nonneg_left (hc.2.2 I₁ I₂ h₁ h₂) ht
  simp only [Pi.smul_apply, smul_eq_mul]
  linarith

/-- A positive multiple of a strictly submodular function is strictly submodular. -/
theorem IsStrictlySubmodular.smul {c : Set α → ℝ} (hc : IsStrictlySubmodular M c) {t : ℝ}
    (ht : 0 < t) : IsStrictlySubmodular M (t • c) := by
  refine ⟨by simp [hc.1], by simp [hc.2.1], fun I₁ I₂ h₁ h₂ h12 h21 => ?_⟩
  have := mul_lt_mul_of_pos_left (hc.2.2 I₁ I₂ h₁ h₂ h12 h21) ht
  simp only [Pi.smul_apply, smul_eq_mul]
  linarith

/-- For `0 < t ≤ 1`, the combination `t c + (1 - t) c'` of a strictly submodular function `c`
and a submodular function `c'` is strictly submodular. -/
theorem IsStrictlySubmodular.smul_add_one_sub_smul {c c' : Set α → ℝ}
    (hc : IsStrictlySubmodular M c) (hc' : IsSubmodular M c') {t : ℝ} (ht₀ : 0 < t)
    (ht₁ : t ≤ 1) : IsStrictlySubmodular M (t • c + (1 - t) • c') :=
  (hc.smul ht₀).add_isSubmodular (hc'.smul (by linarith))

/-- For a finite ground set, the modular function `S ↦ ∑_{j ∈ S ∩ E} m_j` of a weight `m` of
total weight `∑_{j ∈ E} m_j = 0` is submodular (indeed modular). -/
theorem isSubmodular_modular [M.Finite] (m : α → ℝ) (hm : ∑ᶠ j ∈ M.E, m j = 0) :
    IsSubmodular M (fun S => ∑ᶠ j ∈ S ∩ M.E, m j) := by
  refine ⟨by simp, by simpa using hm, fun I₁ I₂ h₁ h₂ => ?_⟩
  have f₁ : I₁.Finite := M.ground_finite.subset h₁
  have f₂ : I₂.Finite := M.ground_finite.subset h₂
  have e := finsum_mem_union_inter (f := m) f₁ f₂
  change ∑ᶠ j ∈ (I₁ ∩ I₂) ∩ M.E, m j + ∑ᶠ j ∈ (I₁ ∪ I₂) ∩ M.E, m j ≤
    ∑ᶠ j ∈ I₁ ∩ M.E, m j + ∑ᶠ j ∈ I₂ ∩ M.E, m j
  rw [Set.inter_eq_left.2 h₁, Set.inter_eq_left.2 h₂,
    Set.inter_eq_left.2 (Set.inter_subset_left.trans h₁),
    Set.inter_eq_left.2 (Set.union_subset h₁ h₂)]
  linarith

/-- For a finite ground set, adding the modular function `S ↦ ∑_{j ∈ S ∩ E} m_j` of a weight of
total weight zero to a submodular function gives a submodular function. -/
theorem IsSubmodular.add_modular [M.Finite] {c : Set α → ℝ} (hc : IsSubmodular M c)
    (m : α → ℝ) (hm : ∑ᶠ j ∈ M.E, m j = 0) :
    IsSubmodular M (fun S => c S + ∑ᶠ j ∈ S ∩ M.E, m j) :=
  hc.add (isSubmodular_modular m hm)

/-- For a finite ground set, adding the modular function `S ↦ ∑_{j ∈ S ∩ E} m_j` of a weight of
total weight zero to a strictly submodular function gives a strictly submodular function. -/
theorem IsStrictlySubmodular.add_modular [M.Finite] {c : Set α → ℝ}
    (hc : IsStrictlySubmodular M c) (m : α → ℝ) (hm : ∑ᶠ j ∈ M.E, m j = 0) :
    IsStrictlySubmodular M (fun S => c S + ∑ᶠ j ∈ S ∩ M.E, m j) :=
  hc.add_isSubmodular (isSubmodular_modular m hm)

/-! ### Linearity and modular invariance of `ℓ(c)` -/

/-- For a finite matroid, `ℓ(c)` is the finite sum `∑_F c_F x_F` over the nonempty proper
flats. -/
theorem ellClass_eq_sum [Fintype (ProperFlat M)] (c : Set α → ℝ) :
    ellClass M c = ∑ F : ProperFlat M, c F.1 • x M F := by
  unfold ellClass x
  rw [finsum_eq_sum_of_fintype, map_sum]
  refine Finset.sum_congr rfl fun F _ => ?_
  rw [← Ideal.Quotient.mkₐ_eq_mk ℝ, map_smul]

/-- For a finite matroid and an element `j`, the class `α_{M,j}` is the finite sum of the `x_F`
over the nonempty proper flats `F` containing `j`. -/
theorem alphaClass_eq_sum [Fintype (ProperFlat M)] (j : α) [DecidablePred fun F : ProperFlat M =>
    j ∈ F.1] : alphaClass M j = ∑ F : ProperFlat M, if j ∈ F.1 then x M F else 0 := by
  unfold alphaClass x
  classical
  simp only [finsum_eq_if]
  rw [finsum_eq_sum_of_fintype, map_sum]
  refine Finset.sum_congr rfl fun F _ => ?_
  split_ifs <;> simp

/-- The class of the zero function is zero. -/
theorem ellClass_zero : ellClass M 0 = 0 := by
  simp [ellClass]

/-- For a finite matroid, `ℓ(c + c') = ℓ(c) + ℓ(c')`. -/
theorem ellClass_add [M.Finite] (c c' : Set α → ℝ) :
    ellClass M (c + c') = ellClass M c + ellClass M c' := by
  have := Fintype.ofFinite (ProperFlat M)
  simp only [ellClass_eq_sum, Pi.add_apply, add_smul, Finset.sum_add_distrib]

/-- For a finite matroid, `ℓ(a c) = a ℓ(c)`. -/
theorem ellClass_smul [M.Finite] (a : ℝ) (c : Set α → ℝ) :
    ellClass M (a • c) = a • ellClass M c := by
  have := Fintype.ofFinite (ProperFlat M)
  simp only [ellClass_eq_sum, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]

/-- For a finite ground set, a sum over a subset of `E` as a sum over `E`. -/
private theorem finsum_mem_eq_sum_ite (hE : M.E.Finite) {S : Set α} (hS : S ⊆ M.E)
    (m : α → ℝ) [DecidablePred (· ∈ S)] :
    ∑ᶠ j ∈ S, m j = ∑ j ∈ hE.toFinset, if j ∈ S then m j else 0 := by
  have hS' : (↑(hE.toFinset.filter (· ∈ S)) : Set α) = S := by
    ext j
    simp only [Finset.coe_filter, Set.Finite.mem_toFinset]
    exact ⟨fun h => h.2, fun h => ⟨hS h, h⟩⟩
  rw [← Finset.sum_filter, ← finsum_mem_coe_finset, hS']

/-- **Modular invariance.** For a finite matroid $M$ with ground set $E$, a weight `m : α → ℝ` and
an element $i \in E$, the class `ellClass M c` of the modular function
$c(S) = \sum_{j \in S \cap E} m_j$ is $\bigl(\sum_{j \in E} m_j\bigr)\,\alpha_{M,i}$, where $m_j$ is
`m j` and $\alpha_{M,i}$ is `alphaClass M i`.

Source: compare Adiprasito, Huh and Katz, *Hodge theory for combinatorial geometries*, Ann. of Math.
188 (2018), Section 4.1. -/
theorem ellClass_modular [M.Finite] (m : α → ℝ) {i : α} (hi : i ∈ M.E) :
    ellClass M (fun S => ∑ᶠ j ∈ S ∩ M.E, m j) = (∑ᶠ j ∈ M.E, m j) • alphaClass M i := by
  classical
  have := Fintype.ofFinite (ProperFlat M)
  have hE := M.ground_finite
  have h1 : ∀ F : ProperFlat M, (∑ᶠ j ∈ F.1 ∩ M.E, m j) • x M F =
      ∑ j ∈ hE.toFinset, if j ∈ F.1 then m j • x M F else 0 := by
    intro F
    rw [Set.inter_eq_left.2 F.2.1.subset_ground, finsum_mem_eq_sum_ite hE F.2.1.subset_ground,
      Finset.sum_smul]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp
  rw [ellClass_eq_sum]
  simp only [h1]
  rw [Finset.sum_comm, finsum_mem_eq_sum_ite hE subset_rfl, Finset.sum_smul]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j ∈ M.E := hE.mem_toFinset.1 hj
  rw [ite_eq_left hj', ← alphaClass_eq M hj' hi, alphaClass_eq_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun F _ => ?_
  split_ifs <;> simp

/-- **Modular invariance of `ℓ(c)`.** For a finite matroid, adding to `c` the modular function
`S ↦ ∑_{j ∈ S ∩ E} m_j` of a weight `m` with `∑_{j ∈ E} m_j = 0` does not change `ℓ(c)`. -/
theorem ellClass_add_modular [M.Finite] (c : Set α → ℝ) (m : α → ℝ)
    (hm : ∑ᶠ j ∈ M.E, m j = 0) :
    ellClass M (fun S => c S + ∑ᶠ j ∈ S ∩ M.E, m j) = ellClass M c := by
  rw [show (fun S => c S + ∑ᶠ j ∈ S ∩ M.E, m j) = c + fun S => ∑ᶠ j ∈ S ∩ M.E, m j from rfl,
    ellClass_add]
  rcases M.E.eq_empty_or_nonempty with h | ⟨i, hi⟩
  · have : IsEmpty (ProperFlat M) := ⟨fun F => F.2.2.1.ne_empty
      (Set.subset_empty_iff.1 (h ▸ F.2.1.subset_ground))⟩
    simp [ellClass, finsum_of_isEmpty]
  · rw [ellClass_modular m hi, hm, zero_smul, add_zero]

/-! ### A positive representative -/

/-- The greedy vertex of the base polytope of `c` for the ordering of the elements of `l` from
its last entry to its first: the head `a` of `a :: l` gets `c(l ∪ {a}) - c(l)`. -/
private noncomputable def greedy [DecidableEq α] (c : Set α → ℝ) : List α → α → ℝ
  | [] => 0
  | a :: l => Function.update (greedy c l) a (c ↑(insert a l.toFinset) - c ↑l.toFinset)

/-- The sum of the greedy vertex over `T ∋ a`, splitting off the head `a`. -/
private theorem greedy_cons_sum [DecidableEq α] (c : Set α → ℝ) {a : α} {l : List α}
    {T : Finset α} (haT : a ∈ T) :
    ∑ j ∈ T, greedy c (a :: l) j =
      ∑ j ∈ T.erase a, greedy c l j + (c ↑(insert a l.toFinset) - c ↑l.toFinset) := by
  rw [← Finset.insert_erase haT, Finset.sum_insert (Finset.notMem_erase a T),
    Finset.erase_insert (Finset.notMem_erase a T), add_comm]
  congr 1
  · refine Finset.sum_congr rfl fun j hj => ?_
    simp only [greedy]
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  · simp only [greedy, Function.update_self]

/-- The sets `T ∩ l` and `T ∪ l` for `a ∈ T ⊆ l ∪ {a}` and `a ∉ l`. -/
private theorem coe_inter_union [DecidableEq α] {a : α} {L T : Finset α} (haL : a ∉ L)
    (haT : a ∈ T) (hT : T ⊆ insert a L) :
    (↑T ∩ ↑L : Set α) = ↑(T.erase a) ∧ (↑T ∪ ↑L : Set α) = ↑(insert a L) := by
  constructor
  · ext x
    simp only [Set.mem_inter_iff, Finset.mem_coe, Finset.mem_erase]
    constructor
    · rintro ⟨hxT, hxL⟩
      exact ⟨fun h => haL (h ▸ hxL), hxT⟩
    · rintro ⟨hxa, hxT⟩
      exact ⟨hxT, (Finset.mem_insert.1 (hT hxT)).resolve_left hxa⟩
  · ext x
    simp only [Set.mem_union, Finset.mem_coe, Finset.mem_insert]
    constructor
    · rintro (hx | hx)
      · exact Finset.mem_insert.1 (hT hx)
      · exact Or.inr hx
    · rintro (rfl | hx)
      · exact Or.inl haT
      · exact Or.inr hx

/-- Each greedy vertex lies in the base polytope: `y(T) ≤ c(T)` for every `T ⊆ l`. -/
private theorem greedy_sum_le [DecidableEq α] {c : Set α → ℝ} (hc : IsSubmodular M c) :
    ∀ l : List α, l.Nodup → (↑l.toFinset : Set α) ⊆ M.E →
      ∀ T ⊆ l.toFinset, ∑ j ∈ T, greedy c l j ≤ c ↑T
  | [], _, _, T, hT => by
    rw [List.toFinset_nil, Finset.subset_empty] at hT
    subst hT
    simp [hc.1]
  | a :: l, hnd, hE, T, hT => by
    rw [List.nodup_cons] at hnd
    have hal : a ∉ l.toFinset := by simpa using hnd.1
    rw [List.toFinset_cons] at hE hT
    have hE' : (↑l.toFinset : Set α) ⊆ M.E :=
      fun x hx => hE (by simp only [Finset.coe_insert]; exact Or.inr hx)
    have IH := greedy_sum_le hc l hnd.2 hE'
    by_cases haT : a ∈ T
    · have hT' : T.erase a ⊆ l.toFinset := fun x hx =>
        (Finset.mem_insert.1 (hT (Finset.mem_of_mem_erase hx))).resolve_left
          (Finset.ne_of_mem_erase hx)
      rw [greedy_cons_sum c haT]
      have h1 := IH _ hT'
      have hTE : (↑T : Set α) ⊆ M.E := fun x hx => hE (Finset.mem_coe.2 (hT hx))
      have hsub := hc.2.2 ↑T ↑l.toFinset hTE hE'
      obtain ⟨e1, e2⟩ := coe_inter_union hal haT hT
      rw [e1, e2] at hsub
      linarith
    · have hT' : T ⊆ l.toFinset := fun x hx =>
        (Finset.mem_insert.1 (hT hx)).resolve_left fun h => haT (h ▸ hx)
      have hsum : ∑ j ∈ T, greedy c (a :: l) j = ∑ j ∈ T, greedy c l j :=
        Finset.sum_congr rfl fun j hj => by
          simp only [greedy]
          exact Function.update_of_ne (fun h : j = a => haT (h ▸ hj)) _ _
      rw [hsum]
      exact IH T hT'

/-- A greedy vertex is strictly below `c` on every `T` that contains the head `a` of the list and
is not the whole list. -/
private theorem greedy_sum_lt [DecidableEq α] {c : Set α → ℝ} (hc : IsStrictlySubmodular M c)
    {a : α} {l : List α} (hnd : (a :: l).Nodup) (hE : (↑(a :: l).toFinset : Set α) ⊆ M.E)
    {T : Finset α} (hT : T ⊆ (a :: l).toFinset) (haT : a ∈ T) (hne : T ≠ (a :: l).toFinset) :
    ∑ j ∈ T, greedy c (a :: l) j < c ↑T := by
  rw [List.nodup_cons] at hnd
  have hal : a ∉ l.toFinset := by simpa using hnd.1
  rw [List.toFinset_cons] at hE hT hne
  have hE' : (↑l.toFinset : Set α) ⊆ M.E :=
    fun x hx => hE (by simp only [Finset.coe_insert]; exact Or.inr hx)
  have hT' : T.erase a ⊆ l.toFinset := fun x hx =>
    (Finset.mem_insert.1 (hT (Finset.mem_of_mem_erase hx))).resolve_left
      (Finset.ne_of_mem_erase hx)
  rw [greedy_cons_sum c haT]
  have h1 := greedy_sum_le hc.isSubmodular l hnd.2 hE' _ hT'
  have hTE : (↑T : Set α) ⊆ M.E := fun x hx => hE (Finset.mem_coe.2 (hT hx))
  have hTL : ¬ (↑T : Set α) ⊆ ↑l.toFinset := fun h => hal (Finset.mem_coe.1 (h haT))
  have hLT : ¬ (↑l.toFinset : Set α) ⊆ ↑T := fun h =>
    hne (Finset.Subset.antisymm hT (Finset.insert_subset haT (Finset.coe_subset.1 h)))
  have hsub := hc.2.2 ↑T ↑l.toFinset hTE hE' hTL hLT
  obtain ⟨e1, e2⟩ := coe_inter_union hal haT hT
  rw [e1, e2] at hsub
  linarith

/-- A greedy vertex has total weight `c(l)` on the whole list. -/
private theorem greedy_sum_self [DecidableEq α] {c : Set α → ℝ} (hc : c ∅ = 0) :
    ∀ l : List α, l.Nodup → ∑ j ∈ l.toFinset, greedy c l j = c ↑l.toFinset
  | [], _ => by simp [hc, greedy]
  | a :: l, hnd => by
    rw [List.nodup_cons] at hnd
    have hal : a ∉ l.toFinset := by simpa using hnd.1
    have ha : a ∈ (a :: l).toFinset := by simp
    rw [greedy_cons_sum c ha, List.toFinset_cons, Finset.erase_insert hal,
      greedy_sum_self hc l hnd.2]
    ring

/-- **Strictly submodular functions dominate a modular function strictly on nonempty proper
subsets.** Let $M$ be a finite
matroid (`[M.Finite]`) with ground set $E$ (`M.E`) and $c$ a real function on sets that is strictly
submodular for $M$ in the normalised sense of `IsStrictlySubmodular M c`: $c(\emptyset) = c(E) = 0$
and $c(I_1 \cap I_2) + c(I_1 \cup I_2) < c(I_1) + c(I_2)$ for incomparable $I_1, I_2 \subseteq E$.
Then there is a weight `m : α → ℝ` with $\sum_{j \in E} m_j = 0$ and
$\sum_{j \in S} m_j < c(S)$ for every nonempty proper subset $S$ of $E$, where $m_j$ is `m j`.

Source: J. Edmonds, *Submodular functions, matroids, and certain polyhedra*, 1970 (via greedy
vertices of the base polytope). -/
theorem IsStrictlySubmodular.exists_modular_lt [M.Finite] {c : Set α → ℝ}
    (hc : IsStrictlySubmodular M c) :
    ∃ m : α → ℝ, ∑ᶠ j ∈ M.E, m j = 0 ∧
      ∀ S ⊆ M.E, S.Nonempty → S ≠ M.E → ∑ᶠ j ∈ S, m j < c S := by
  classical
  have hE := M.ground_finite
  set s := hE.toFinset with hs
  have hsE : (↑s : Set α) = M.E := hE.coe_toFinset
  let L : α → List α := fun t => t :: (s.erase t).toList
  have hnd : ∀ t, (L t).Nodup := fun t =>
    List.nodup_cons.2 ⟨by simp, Finset.nodup_toList _⟩
  have hLs : ∀ t ∈ s, (L t).toFinset = s := fun t ht => by
    simp only [L, List.toFinset_cons, Finset.toList_toFinset, Finset.insert_erase ht]
  have hLE : ∀ t ∈ s, (↑(L t).toFinset : Set α) ⊆ M.E := fun t ht => by
    rw [hLs t ht, hsE]
  refine ⟨fun j => (s.card : ℝ)⁻¹ * ∑ t ∈ s, greedy c (L t) j, ?_, ?_⟩
  · rw [finsum_mem_eq_finite_toFinset_sum _ hE, ← hs, ← Finset.mul_sum, Finset.sum_comm]
    have : ∀ t ∈ s, ∑ j ∈ s, greedy c (L t) j = 0 := fun t ht => by
      have h := greedy_sum_self hc.1 (L t) (hnd t)
      rw [hLs t ht, hsE, hc.2.1] at h
      exact h
    rw [Finset.sum_eq_zero this, mul_zero]
  · intro S hS ⟨t, ht⟩ hne
    have hSf : S.Finite := hE.subset hS
    set T := hSf.toFinset with hT
    have hTS : (↑T : Set α) = S := hSf.coe_toFinset
    have hts : t ∈ s := hE.mem_toFinset.2 (hS ht)
    have hTs : T ⊆ s := fun x hx => hE.mem_toFinset.2 (hS (hSf.mem_toFinset.1 hx))
    rw [finsum_mem_eq_finite_toFinset_sum _ hSf, ← hT, ← Finset.mul_sum, Finset.sum_comm]
    have hcard : (0 : ℝ) < s.card := by exact_mod_cast Finset.card_pos.2 ⟨t, hts⟩
    rw [inv_mul_lt_iff₀ hcard]
    have key : ∑ t' ∈ s, ∑ j ∈ T, greedy c (L t') j < ∑ _t' ∈ s, c S := by
      refine Finset.sum_lt_sum (fun t' ht' => ?_) ⟨t, hts, ?_⟩
      · have h := greedy_sum_le hc.isSubmodular (L t') (hnd t') (hLE t' ht') T
          (by rw [hLs t' ht']; exact hTs)
        rwa [hTS] at h
      · have h := greedy_sum_lt hc (hnd t) (hLE t hts) (T := T) (by rw [hLs t hts]; exact hTs)
          (hSf.mem_toFinset.2 ht) (by
            rw [hLs t hts]
            intro h
            apply hne
            rw [← hTS, ← hsE, h])
        rwa [hTS] at h
    rwa [Finset.sum_const, nsmul_eq_mul] at key

/-- **A positive representative of $\ell(c)$.** Let $M$ be a finite matroid (`[M.Finite]`) with
ground set $E$ (`M.E`), $c$ a strictly submodular function for $M$ (`IsStrictlySubmodular M c`),
and $\ell(\cdot)$ the class `ellClass M`. Then there is a strictly submodular function $c'$ for $M$
with $\ell(c') = \ell(c)$ and $c'(S) > 0$ for every nonempty proper subset $S$ of $E$. -/
theorem IsStrictlySubmodular.exists_pos [M.Finite] {c : Set α → ℝ}
    (hc : IsStrictlySubmodular M c) :
    ∃ c' : Set α → ℝ, IsStrictlySubmodular M c' ∧ ellClass M c' = ellClass M c ∧
      ∀ S ⊆ M.E, S.Nonempty → S ≠ M.E → 0 < c' S := by
  obtain ⟨m, hm, hlt⟩ := hc.exists_modular_lt
  have hm' : ∑ᶠ j ∈ M.E, -m j = 0 := by
    rw [finsum_mem_neg_distrib _ M.ground_finite, hm, neg_zero]
  refine ⟨fun S => c S + ∑ᶠ j ∈ S ∩ M.E, -m j, hc.add_modular _ hm',
    ellClass_add_modular c _ hm', fun S hS hne hSE => ?_⟩
  have h := hlt S hS hne hSE
  simp only
  rw [Set.inter_eq_left.2 hS, finsum_mem_neg_distrib _ (M.ground_finite.subset hS)]
  linarith

/-! ### Minors -/

/-- **Pullback along deletion.** If `c` is submodular for the deletion `M ＼ D`, then
`S ↦ c(S \ D)` is submodular for `M`. -/
theorem IsSubmodular.comp_diff {D : Set α} {c : Set α → ℝ} (hc : IsSubmodular (M ＼ D) c) :
    IsSubmodular M (fun S => c (S \ D)) := by
  refine ⟨by simpa using hc.1, hc.2.1, fun I₁ I₂ h₁ h₂ => ?_⟩
  have h := hc.2.2 (I₁ \ D) (I₂ \ D) (Set.sdiff_subset_sdiff_left h₁)
    (Set.sdiff_subset_sdiff_left h₂)
  have e : (I₁ \ D) ∩ (I₂ \ D) = (I₁ ∩ I₂) \ D := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_sdiff]
    tauto
  rw [e, ← Set.union_sdiff_distrib] at h
  exact h

/-- **Pullback along deletion.** If `c` is strictly submodular for the deletion `M ＼ D`, then
`S ↦ c(S \ D)` is submodular for `M` (in general not strictly). -/
theorem IsStrictlySubmodular.comp_diff {D : Set α} {c : Set α → ℝ}
    (hc : IsStrictlySubmodular (M ＼ D) c) : IsSubmodular M (fun S => c (S \ D)) :=
  hc.isSubmodular.comp_diff

/-- The indicator `K ↦ [j ∉ K]` is modular. -/
private theorem ite_not_mem_modular (j : α) (K₁ K₂ : Set α) [Decidable (j ∈ K₁)]
    [Decidable (j ∈ K₂)] [Decidable (j ∈ K₁ ∩ K₂)] [Decidable (j ∈ K₁ ∪ K₂)] :
    ((if j ∈ K₁ ∩ K₂ then 0 else 1) + (if j ∈ K₁ ∪ K₂ then 0 else 1) : ℝ) =
      (if j ∈ K₁ then 0 else 1) + (if j ∈ K₂ then 0 else 1) := by
  by_cases a : j ∈ K₁ <;> by_cases b : j ∈ K₂ <;> simp [a, b]

/-- The indicator `K ↦ [i ∈ K]` is modular. -/
private theorem ite_mem_modular (i : α) (K₁ K₂ : Set α) [Decidable (i ∈ K₁)]
    [Decidable (i ∈ K₂)] [Decidable (i ∈ K₁ ∩ K₂)] [Decidable (i ∈ K₁ ∪ K₂)] :
    ((if i ∈ K₁ ∩ K₂ then 1 else 0) + (if i ∈ K₁ ∪ K₂ then 1 else 0) : ℝ) =
      (if i ∈ K₁ then 1 else 0) + (if i ∈ K₂ then 1 else 0) := by
  by_cases a : i ∈ K₁ <;> by_cases b : i ∈ K₂ <;> simp [a, b]

/-- Sets disjoint from `F` stay incomparable after adding `F`. -/
private theorem not_union_subset_union {F K K' : Set α} (hK : Disjoint K F) (h : ¬ K ⊆ K') :
    ¬ K ∪ F ⊆ K' ∪ F := by
  intro h'
  apply h
  intro x hx
  exact (h' (Or.inl hx)).resolve_right (Set.disjoint_left.1 hK hx)

/-- **Contraction to the star of a flat** (the first factor of the star restriction). If `c` is
submodular for `M`, `F ⊆ E` and `j ∈ E \ F`, then the function
`K ↦ c(K ∪ F) - c(F) [j ∉ K]` is submodular for the contraction `M ／ F`, whose ground set is
`E \ F`. -/
theorem IsSubmodular.contract {c : Set α → ℝ} (hc : IsSubmodular M c) {F : Set α}
    (hF : F ⊆ M.E) {j : α} (hj : j ∈ M.E \ F) [∀ K : Set α, Decidable (j ∈ K)] :
    IsSubmodular (M ／ F) (fun K => c (K ∪ F) - c F * if j ∈ K then 0 else 1) := by
  refine ⟨by simp, ?_, fun K₁ K₂ h₁ h₂ => ?_⟩
  · change c ((M.E \ F) ∪ F) - c F * (if j ∈ M.E \ F then 0 else 1) = 0
    rw [Set.sdiff_union_of_subset hF, ite_eq_left hj, hc.2.1]
    ring
  have hsub : ∀ {K : Set α}, K ⊆ (M ／ F).E → K ∪ F ⊆ M.E :=
    fun h => Set.union_subset (h.trans Set.sdiff_subset) hF
  have key := hc.2.2 _ _ (hsub h₁) (hsub h₂)
  rw [← Set.inter_union_distrib_right, ← Set.union_union_distrib_right] at key
  have e := congrArg (c F * ·) (ite_not_mem_modular j K₁ K₂)
  simp only [mul_add] at e
  beta_reduce
  linarith

/-- **Contraction to the star of a flat** (the first factor of the star restriction). If `c` is
strictly submodular for `M`, `F ⊆ E` and `j ∈ E \ F`, then the function
`K ↦ c(K ∪ F) - c(F) [j ∉ K]` is strictly submodular for the contraction `M ／ F`, whose ground
set is `E \ F`. -/
theorem IsStrictlySubmodular.contract {c : Set α → ℝ} (hc : IsStrictlySubmodular M c)
    {F : Set α} (hF : F ⊆ M.E) {j : α} (hj : j ∈ M.E \ F) [∀ K : Set α, Decidable (j ∈ K)] :
    IsStrictlySubmodular (M ／ F) (fun K => c (K ∪ F) - c F * if j ∈ K then 0 else 1) := by
  refine ⟨(hc.isSubmodular.contract hF hj).1, (hc.isSubmodular.contract hF hj).2.1,
    fun K₁ K₂ h₁ h₂ h12 h21 => ?_⟩
  have hsub : ∀ {K : Set α}, K ⊆ (M ／ F).E → K ∪ F ⊆ M.E :=
    fun h => Set.union_subset (h.trans Set.sdiff_subset) hF
  have hdisj : ∀ {K : Set α}, K ⊆ (M ／ F).E → Disjoint K F :=
    fun h => Set.disjoint_left.2 fun _ hx => (h hx).2
  have key := hc.2.2 _ _ (hsub h₁) (hsub h₂) (not_union_subset_union (hdisj h₁) h12)
    (not_union_subset_union (hdisj h₂) h21)
  rw [← Set.inter_union_distrib_right, ← Set.union_union_distrib_right] at key
  have e := congrArg (c F * ·) (ite_not_mem_modular j K₁ K₂)
  simp only [mul_add] at e
  beta_reduce
  linarith

/-- **Restriction to the star of a flat** (the second factor of the star restriction). If `c` is
submodular for `M`, `F ⊆ E` and `i ∈ F`, then the function `K ↦ c(K) - c(F) [i ∈ K]` is
submodular for the restriction `M ↾ F`, whose ground set is `F`. -/
theorem IsSubmodular.restrict {c : Set α → ℝ} (hc : IsSubmodular M c) {F : Set α}
    (hF : F ⊆ M.E) {i : α} (hi : i ∈ F) [∀ K : Set α, Decidable (i ∈ K)] :
    IsSubmodular (M ↾ F) (fun K => c K - c F * if i ∈ K then 1 else 0) := by
  refine ⟨by simp [hc.1], by simp [hi], fun K₁ K₂ h₁ h₂ => ?_⟩
  have key := hc.2.2 K₁ K₂ (h₁.trans hF) (h₂.trans hF)
  have e := congrArg (c F * ·) (ite_mem_modular i K₁ K₂)
  simp only [mul_add] at e
  beta_reduce
  linarith

/-- **Restriction to the star of a flat** (the second factor of the star restriction). If `c` is
strictly submodular for `M`, `F ⊆ E` and `i ∈ F`, then the function `K ↦ c(K) - c(F) [i ∈ K]`
is strictly submodular for the restriction `M ↾ F`, whose ground set is `F`. -/
theorem IsStrictlySubmodular.restrict {c : Set α → ℝ} (hc : IsStrictlySubmodular M c)
    {F : Set α} (hF : F ⊆ M.E) {i : α} (hi : i ∈ F) [∀ K : Set α, Decidable (i ∈ K)] :
    IsStrictlySubmodular (M ↾ F) (fun K => c K - c F * if i ∈ K then 1 else 0) := by
  refine ⟨by simp [hc.1], by simp [hi], fun K₁ K₂ h₁ h₂ h12 h21 => ?_⟩
  have key := hc.2.2 K₁ K₂ (h₁.trans hF) (h₂.trans hF) h12 h21
  have e := congrArg (c F * ·) (ite_mem_modular i K₁ K₂)
  simp only [mul_add] at e
  beta_reduce
  linarith

end MathlibExt.Combinatorics.Matroid.Chow
