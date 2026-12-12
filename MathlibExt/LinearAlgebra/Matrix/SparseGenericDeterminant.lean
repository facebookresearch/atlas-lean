/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.Irreducible
public import Mathlib.LinearAlgebra.Matrix.MvPolynomial
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.Variables
import Mathlib.Combinatorics.Hall.Finite

/-!
# Irreducibility of a sparse generic determinant

Move a transversal onto the diagonal. In a strongly connected block every allowed entry
belongs to a transversal. The determinant has degree at most one in each variable, so a
factorization partitions its variables. Mixing two nonsingular permutation specializations
along this partition must preserve nonsingularity. A zero row or column in a mixed matrix
then rules out putting the entries of a transversal in different factors from the diagonal
entries in their row or column.
-/

public section

open Matrix MvPolynomial Finset Relation

namespace MetaMathlibExt.Matrix

private theorem matching_through {ι : Type*} [Finite ι] (r : ι → ι → Prop)
    (loops : ∀ i, r i i) {a b : ι} (hab : r a b) (back : ReflTransGen r b a) :
    ∃ σ : Equiv.Perm ι, σ a = b ∧ ∀ j, r j (σ j) := by
  classical
  let _ := Fintype.ofFinite ι
  let N (i : ι) := if i = a then {b} else (univ.filter (r i)).erase b
  have hall {s : Finset ι} (ha : a ∉ s) : s.card ≤ (s.biUnion N).card := by
    have stay {i : ι} (hi : i ∈ s) (hb : i ≠ b) : i ∈ s.biUnion N :=
      mem_biUnion.mpr ⟨i, hi, by simp [N, ne_of_mem_of_not_mem hi ha, hb, loops]⟩
    by_cases hb : b ∈ s
    · have exitEdge : ∃ u ∈ s, ∃ v ∉ s, r u v := by
        by_contra! noExit
        have closed {z} (p : ReflTransGen r b z) : z ∈ s := by
          induction p with
          | refl => exact hb
          | tail _ e ih => by_contra hn; exact noExit _ ih _ hn e
        exact ha (closed back)
      obtain ⟨u, hu, v, hv, e⟩ := exitEdge
      have hvb : v ≠ b := fun h ↦ hv (h.symm ▸ hb)
      have hsub : insert v (s.erase b) ⊆ s.biUnion N := by
        intro z hz
        rcases mem_insert.mp hz with rfl | hz
        · exact mem_biUnion.mpr ⟨u, hu, by simp [N, ne_of_mem_of_not_mem hu ha, hvb, e]⟩
        · exact stay (mem_erase.mp hz).2 (mem_erase.mp hz).1
      simpa only [card_insert_of_notMem (fun h ↦ hv (mem_of_mem_erase h)), card_erase_add_one hb]
        using card_le_card hsub
    · exact card_le_card fun i hi ↦ stay hi (ne_of_mem_of_not_mem hi hb)
  have hAll (s : Finset ι) : s.card ≤ (s.biUnion N).card := by
    by_cases ha : a ∈ s
    · let t := s.erase a
      have hat : a ∉ t := notMem_erase _ _
      have hbt : b ∉ t.biUnion N := by
        intro h
        obtain ⟨i, hi, hb⟩ := mem_biUnion.mp h
        simp [N, ne_of_mem_of_not_mem hi hat] at hb
      have hsub : insert b (t.biUnion N) ⊆ s.biUnion N := by
        intro z hz
        rcases mem_insert.mp hz with rfl | hz
        · exact mem_biUnion.mpr ⟨a, ha, by simp [N]⟩
        · obtain ⟨i, hi, hz⟩ := mem_biUnion.mp hz
          exact mem_biUnion.mpr ⟨i, mem_of_mem_erase hi, hz⟩
      have h₁ := hall hat
      have h₂ := card_le_card hsub
      rw [card_insert_of_notMem hbt] at h₂
      have h₃ : t.card + 1 = s.card := card_erase_add_one ha
      omega
    · exact hall ha
  obtain ⟨f, hf, hN⟩ := (all_card_le_biUnion_card_iff_existsInjective' N).1 hAll
  have hfa : f a = b := by simpa [N] using hN a
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf), hfa, ?_⟩
  intro j
  change r j (f j)
  by_cases hj : j = a
  · simpa [hj, hfa] using hab
  · have hj' : f j ∈ (univ.filter (r j)).erase b := by simpa [N, hj] using hN j
    exact (mem_filter.mp (mem_of_mem_erase hj')).2

open scoped Classical in
private theorem deg_bound {ι υ K : Type*} [Fintype ι] [DecidableEq ι] [Field K]
    (e : ι × ι ↪ υ) {A : Matrix ι ι (MvPolynomial υ K)}
    (hA : ∀ i j, A i j = 0 ∨ A i j = X (e (i, j))) (z : υ) :
    degreeOf z A.det ≤ if ∃ i j, z = e (i, j) ∧ A i j ≠ 0 then 1 else 0 := by
  classical
  rw [det_apply']
  apply (degreeOf_sum_le ..).trans (Finset.sup_le ?_)
  intro σ _
  let c : K := (Equiv.Perm.sign σ : ℤ)
  change degreeOf z ((Equiv.Perm.sign σ : MvPolynomial υ K) * ∏ j, A (σ j) j) ≤ _
  rw [show (Equiv.Perm.sign σ : MvPolynomial υ K) = C c by simp [c]]
  apply (degreeOf_C_mul_le ..).trans ((degreeOf_prod_le ..).trans ?_)
  by_cases hz : ∃ i j, z = e (i, j) ∧ A i j ≠ 0
  · rw [ite_eq_left hz]
    obtain ⟨i, j, rfl, _⟩ := hz
    calc
      _ ≤ ∑ k : ι, if j = k then 1 else 0 := by
        apply sum_le_sum
        intro k _
        rcases hA (σ k) k with h | h
        · simp [h]
        · by_cases hj : j = k <;> by_cases hi : i = σ k <;>
            simp [h, degreeOf_X, e.injective.eq_iff, hj, hi]
      _ = 1 := by simp
  · rw [ite_eq_right hz]
    apply Nat.le_zero.mpr (sum_eq_zero fun j _ ↦ ?_)
    by_cases h : A (σ j) j = 0
    · simp [h]
    · have hne : z ≠ e (σ j, j) := fun he ↦ hz ⟨_, _, he, h⟩
      simp [(hA _ _).resolve_left h, degreeOf_X, hne]

/-- The assignment equal to one on the transversal of `σ` and zero on other variables.

Sources: derived here in the proof of the sparse determinant criterion. -/
private noncomputable def permValue {ι υ K : Type*} [Field K] [DecidableEq ι]
    (e : ι × ι ↪ υ) (σ : Equiv.Perm ι) : υ → K :=
  Function.extend e (fun p ↦ if p.1 = σ p.2 then 1 else 0) 0

private theorem eval_perm {ι υ K : Type*} [Fintype ι] [DecidableEq ι] [Field K]
    (e : ι × ι ↪ υ) {A : Matrix ι ι (MvPolynomial υ K)}
    (hA : ∀ i j, A i j = 0 ∨ A i j = X (e (i, j))) {σ : Equiv.Perm ι}
    (hσ : ∀ j, A (σ j) j ≠ 0) : eval (permValue e σ) A.det ≠ 0 := by
  classical
  have he : (eval (permValue e σ)).mapMatrix A = (1 : Matrix ι ι K).submatrix id σ := by
    ext i j
    by_cases hij : i = σ j
    · subst i
      simp [(hA _ _).resolve_left (hσ j), permValue, e.injective.extend_apply, Matrix.one_apply]
    · rcases hA i j with h | h <;>
        simp [h, permValue, e.injective.extend_apply, hij]
  rw [RingHom.map_det, he, det_permute', det_one, mul_one]
  exact ((Equiv.Perm.sign σ).isUnit.map (Int.castRingHom K)).ne_zero

private theorem eval_mix {υ K : Type*} [Field K] [DecidableEq υ] {p q : MvPolynomial υ K}
    (dis : Disjoint p.vars q.vars) {v w : υ → K}
    (hv : eval v (p * q) ≠ 0) (hw : eval w (p * q) ≠ 0) :
    eval (fun z ↦ if z ∈ p.vars then v z else w z) (p * q) ≠ 0 := by
  rw [map_mul] at hv hw ⊢
  apply mul_ne_zero
  · convert left_ne_zero_of_mul hv using 1
    exact eval₂Hom_congr' rfl (fun i hi _ ↦ by simp [hi]) rfl
  · convert right_ne_zero_of_mul hw using 1
    exact eval₂Hom_congr' rfl (fun i hi _ ↦ by simp [Finset.disjoint_right.mp dis hi]) rfl

/-- For a nonempty finite square matrix over a polynomial ring over a field, suppose each
entry is zero or the variable assigned injectively to that position, and the diagonal has
no zeros. If the directed support is strongly connected, its determinant is an irreducible
polynomial, even in the ambient ring containing variables unused by this block.

Sources: Brualdi and Ryser, *Combinatorial Matrix Theory*, Theorems 4.2.6 and 9.2.4;
Wang, Huang, Antoneli and Golubitsky, *The structure of infinitesimal homeostasis in
input–output networks*, Theorem 1.11, doi:10.1007/s00285-021-01614-1. -/
theorem irreducible_det_of_generic_support {ι υ K : Type*} [Fintype ι] [Nonempty ι]
    [DecidableEq ι] [Field K] (e : ι × ι ↪ υ) {A : Matrix ι ι (MvPolynomial υ K)}
    (hA : ∀ i j, A i j = 0 ∨ A i j = X (e (i, j))) (hd : ∀ i, A i i ≠ 0)
    (hc : IsSupportIrreducible A) : Irreducible A.det := by
  classical
  have hId := eval_perm e hA (σ := Equiv.refl ι) hd
  have hn : A.det ≠ 0 := fun h ↦ hId (by rw [h, map_zero])
  constructor
  · intro hu
    have h := hu.map (eval (0 : υ → K))
    rw [RingHom.map_det, Matrix.det_eq_zero_of_row_eq_zero (Classical.arbitrary ι)] at h
    · exact not_isUnit_zero h
    · intro j
      rcases hA (Classical.arbitrary ι) j with hz | hz <;> simp [hz]
  · intro p q heq
    have hpq : p * q ≠ 0 := heq ▸ hn
    have hp := left_ne_zero_of_mul hpq
    have hq := right_ne_zero_of_mul hpq
    have db (z : υ) := deg_bound e hA z
    simp_rw [heq, degreeOf_mul_eq hp hq] at db
    have dis : Disjoint p.vars q.vars := by
      apply Finset.disjoint_left.mpr
      intro z h1 h2
      have hb := db z
      have := mem_vars_iff_degreeOf_ne_zero.mp h1
      have := mem_vars_iff_degreeOf_ne_zero.mp h2
      split at hb <;> omega
    let mix (σ τ : Equiv.Perm ι) (z : υ) : K :=
      if z ∈ p.vars then permValue e τ z else permValue e σ z
    have mix_det {σ τ : Equiv.Perm ι} (hs : ∀ j, A (σ j) j ≠ 0) (ht : ∀ j, A (τ j) j ≠ 0) :
        ((eval (mix σ τ)).mapMatrix A).det ≠ 0 := by
      rw [← RingHom.map_det, heq]
      apply eval_mix dis <;> rw [← heq]
      · exact eval_perm e hA ht
      · exact eval_perm e hA hs
    have col {σ τ : Equiv.Perm ι} (hs : ∀ j, A (σ j) j ≠ 0) (ht : ∀ j, A (τ j) j ≠ 0)
        (j : ι) (h₁ : e (σ j, j) ∈ p.vars) : e (τ j, j) ∈ p.vars := by
      by_contra h₂
      apply mix_det hs ht
      apply det_eq_zero_of_column_eq_zero j
      intro i
      rcases hA i j with h | h
      · simp [h]
      · by_cases hm : e (i, j) ∈ p.vars
        · have hij : i ≠ τ j := fun eq ↦ h₂ (eq ▸ hm)
          simp [h, mix, hm, permValue, e.injective.extend_apply, hij]
        · have hij : i ≠ σ j := fun eq ↦ hm (eq.symm ▸ h₁)
          simp [h, mix, hm, permValue, e.injective.extend_apply, hij]
    have row {σ τ : Equiv.Perm ι} (hs : ∀ j, A (σ j) j ≠ 0) (ht : ∀ j, A (τ j) j ≠ 0)
        (j : ι) (h₁ : e (j, σ.symm j) ∈ p.vars) : e (j, τ.symm j) ∈ p.vars := by
      by_contra h₂
      apply mix_det hs ht
      apply det_eq_zero_of_row_eq_zero j
      intro i
      rcases hA j i with h | h
      · simp [h]
      · by_cases hm : e (j, i) ∈ p.vars
        · have hji : j ≠ τ i := fun eq ↦ h₂ (by simpa [eq] using hm)
          simp [h, mix, hm, permValue, e.injective.extend_apply, hji]
        · have hji : j ≠ σ i := fun eq ↦ hm (by simpa [eq] using h₁)
          simp [h, mix, hm, permValue, e.injective.extend_apply, hji]
    have edge {i j} (h : A i j ≠ 0) :
        (e (i, i) ∈ p.vars ↔ e (i, j) ∈ p.vars) ∧ (e (i, j) ∈ p.vars ↔ e (j, j) ∈ p.vars) := by
      have back : ReflTransGen (fun a b ↦ A a b ≠ 0) j i :=
        ReflTransGen.mono (r := fun a b ↦ a ≠ b ∧ A a b ≠ 0) (fun _ _ t ↦ t.2) _ _ (hc j i)
      obtain ⟨σ, hσ, ht⟩ := matching_through (fun x y ↦ A y x ≠ 0) hd h (reflTransGen_swap.mpr back)
      have hi : σ.symm i = j := σ.symm_apply_eq.mpr hσ.symm
      have hid : ∀ j, A (Equiv.refl ι j) j ≠ 0 := hd
      constructor
      · simpa only [Equiv.refl_symm, Equiv.refl_apply, hi] using
          Iff.intro (row hid ht i) (row ht hid i)
      · simpa only [Equiv.refl_apply, hσ] using Iff.intro (col ht hid j) (col hid ht j)
    have sameDiag (i j : ι) : e (i, i) ∈ p.vars → e (j, j) ∈ p.vars := by
      intro h
      induction hc i j with
      | refl => exact h
      | tail _ step ih => exact ((edge step.2).1.trans (edge step.2).2).mp ih
    have occurs {z : υ} (h : z ∈ p.vars ∨ z ∈ q.vars) : ∃ i j, z = e (i, j) ∧ A i j ≠ 0 := by
      by_contra hz
      have hb := db z
      rw [ite_eq_right hz] at hb
      rcases h with h | h <;> have := mem_vars_iff_degreeOf_ne_zero.mp h <;> omega
    have unit {f : MvPolynomial υ K} (hf : f ≠ 0) (hv : f.vars = ∅) : IsUnit f := by
      obtain h := vars_eq_empty_iff_eq_C.mp hv
      have hcoeff : f.coeff 0 ≠ 0 := fun hc ↦ hf (by simpa [hc] using h)
      exact h ▸ (isUnit_iff_ne_zero.mpr hcoeff).map C
    let a := Classical.arbitrary ι
    by_cases h : e (a, a) ∈ p.vars
    · right
      apply unit hq (Finset.eq_empty_iff_forall_notMem.mpr ?_)
      intro z hz
      obtain ⟨i, j, rfl, hij⟩ := occurs (Or.inr hz)
      exact Finset.disjoint_left.mp dis ((edge hij).1.mp (sameDiag a i h)) hz
    · left
      apply unit hp (Finset.eq_empty_iff_forall_notMem.mpr ?_)
      intro z hz
      obtain ⟨i, j, rfl, hij⟩ := occurs (Or.inl hz)
      exact h (sameDiag i a ((edge hij).1.mpr hz))

end MetaMathlibExt.Matrix
