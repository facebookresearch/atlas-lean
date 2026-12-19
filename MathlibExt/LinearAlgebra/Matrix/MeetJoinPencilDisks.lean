/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import Mathlib.LinearAlgebra.Matrix.Gershgorin
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Gershgorin disks for the meet matrix relative to the join matrix

Möbius inversion on a finite lower set converts the generalized eigenvalue problem into an
ordinary one. Its entries are double Möbius sums over reciprocal join values. The ambient
lattice need not be finite, and the joins need not lie in the indexing set.
-/

open Finset IncidenceAlgebra

namespace Matrix.MeetJoinPencil

variable {P : Type*} [Lattice P] [LocallyFiniteOrder P] [DecidableEq P]
private abbrev Sq (S : Finset P) := Matrix S S ℂ
private noncomputable def E (S : Finset P) : Sq S := by
  classical exact fun i a ↦ if a.val ≤ i.val then 1 else 0
private noncomputable def H (S : Finset P) : Sq S := fun i a ↦ mu ℂ a.val i.val
private def meetM (S : Finset P) (g : P → ℂ) : Sq S := fun i j ↦ g (i.val ⊓ j.val)
private def joinM (S : Finset P) (g : P → ℂ) : Sq S := fun i j ↦ g (i.val ⊔ j.val)
private noncomputable def weights (S : Finset P) (g : P → ℂ) : S → ℂ := H S *ᵥ fun a ↦ g a.val
-- Every ambient interval ending in the lower set stays inside it.
private theorem EH (S : Finset P) (low : IsLowerSet (S : Set P)) : E S * H S = 1 := by
  classical
  ext i j
  let u : P → ℂ := fun a ↦ if a ≤ i.val then mu ℂ j.val a else 0
  have h1 : (E S * H S) i j = ∑ a ∈ S, u a := by
    rw [Matrix.mul_apply, ← Finset.sum_attach S u]
    apply sum_congr rfl; intro a _; simp [u, E, H, ite_mul]
  rw [h1]
  have sub : Icc j.val i.val ⊆ S := fun a ha ↦ low (mem_Icc.mp ha).2 i.property
  rw [← Finset.sum_subset sub (fun a _ ha ↦ by
    by_cases hi : a ≤ i.val
    · have hj : ¬j.val ≤ a := fun hj ↦ ha (mem_Icc.mpr ⟨hj, hi⟩)
      simp [u, hi,IncidenceAlgebra.apply_eq_zero_of_not_le hj]
    · simp [u, hi])]
  calc
    _ = ∑ a ∈ Icc j.val i.val, mu ℂ j.val a :=
      sum_congr rfl fun a ha ↦ ite_eq_left (mem_Icc.mp ha).2
    _ = _ := by rw [sum_Icc_mu_right]; simp [Matrix.one_apply, eq_comm]

private theorem meet_factor (S : Finset P) (low : IsLowerSet (S : Set P)) (g : P → ℂ) :
    meetM S g = E S * diagonal (weights S g) * (E S)ᵀ := by
  classical
  have hz : E S *ᵥ weights S g = fun a : S ↦ g a.val := by
    rw [weights, mulVec_mulVec, EH S low, one_mulVec]
  ext i j
  let k : S := ⟨i.val ⊓ j.val, low inf_le_left i.property⟩
  calc
    _ = (E S *ᵥ weights S g) k := (congrFun hz k).symm
    _ = _ := by
      rw [Matrix.mul_apply]; apply sum_congr rfl; intro a _
      simp [E, k, Matrix.mul_diagonal, le_inf_iff, ite_mul, mul_ite]; split_ifs <;> simp_all

private noncomputable def reduced (S : Finset P) (f : P → ℂ) : Sq S := fun i j ↦
  (weights S (fun a ↦ (f a)⁻¹) i)⁻¹ * ∑ a : S, ∑ b : S,
    mu ℂ a.val i.val * mu ℂ b.val j.val / f (a.val ⊔ b.val)

private theorem reduce_eq (S : Finset P) (f : P → ℂ) (nz : ∀ a, f a ≠ 0)
    (semi : ∀ a b, f (a ⊓ b) * f (a ⊔ b) = f a * f b) :
    let r := diagonal (fun i : S ↦ (f i.val)⁻¹)
    let N := H S * r
    let w := weights S (fun a ↦ (f a)⁻¹)
    reduced S f = diagonal (fun i ↦ (w i)⁻¹) * (N * meetM S f * Nᵀ) := by
  intro r N w
  have hrec (a b : S) : f (a.val ⊓ b.val) / (f a.val * f b.val) = (f (a.val ⊔ b.val))⁻¹ := by
    field_simp [nz]; linear_combination semi a.val b.val
  ext i j
  rw [Matrix.diagonal_mul]; apply congrArg ((w i)⁻¹ * ·)
  have hN (i j : S) : N i j = mu ℂ j.val i.val * (f j.val)⁻¹ := Matrix.mul_diagonal ..
  rw [Matrix.mul_apply]; simp only [Matrix.mul_apply, Finset.sum_mul, transpose_apply, hN, meetM]
  rw [Finset.sum_comm]; apply sum_congr rfl; intro a _; apply sum_congr rfl; intro b _
  rw [div_eq_mul_inv, ← hrec]; ring

-- For J = T L Tᵀ, change variables by y = Tᵀx. Both transformations are invertible.
private theorem transport {ι : Type*} [Fintype ι] [DecidableEq ι] (M J T N L K B : Matrix ι ι ℂ)
    (hT : T * N = 1) (hL : L * K = 1) (hJ : J = T * L * Tᵀ) (hB : B = K * (N * M * Nᵀ))
    (z : ℂ) : (∃ x : ι → ℂ, x ≠ 0 ∧ M *ᵥ x = z • (J *ᵥ x)) ↔
      Module.End.HasEigenvalue (Matrix.toLin' B) z := by
  have hN := mul_eq_one_comm.mp hT
  have hK := mul_eq_one_comm.mp hL
  have hTN : Tᵀ * Nᵀ = 1 := by rw [← transpose_mul, hN, transpose_one]
  have hNT : Nᵀ * Tᵀ = 1 := by rw [← transpose_mul, hT, transpose_one]
  have hleft : T * L * B = M * Nᵀ := by
    rw [hB]; simp only [← Matrix.mul_assoc]
    rw [Matrix.mul_assoc T L K, hL, mul_one, hT, one_mul]
  have hright : B * Tᵀ = K * N * M := by
    rw [hB]; simp only [Matrix.mul_assoc, hNT, Matrix.mul_one]
  constructor
  · rintro ⟨x, hx, he⟩
    let y := Tᵀ *ᵥ x
    have hy : y ≠ 0 := fun hh ↦ hx (by
      simpa only [y, mulVec_mulVec, hNT, one_mulVec, mulVec_zero] using congrArg (Nᵀ *ᵥ ·) hh)
    have hy' : B *ᵥ y = z • y := by
      change B *ᵥ (Tᵀ *ᵥ x) = _
      rw [mulVec_mulVec, hright, ← mulVec_mulVec, he, mulVec_smul, hJ]
      congr 1
      simp only [mulVec_mulVec, Matrix.mul_assoc, y]
      rw [← Matrix.mul_assoc N T, hN, Matrix.one_mul, ← Matrix.mul_assoc K L, hK, Matrix.one_mul]
    exact Module.End.hasEigenvalue_of_hasEigenvector
      (Module.End.hasEigenvector_iff.mpr ⟨Module.End.mem_eigenspace_iff.mpr hy', hy⟩)
  · intro hz
    obtain ⟨y, hy, hne⟩ := hz.exists_hasEigenvector
    have he : B *ᵥ y = z • y := Module.End.mem_eigenspace_iff.mp hy
    let x := Nᵀ *ᵥ y
    have hx : x ≠ 0 := fun hh ↦ hne (by
      simpa only [x, mulVec_mulVec, hTN, one_mulVec, mulVec_zero] using congrArg (Tᵀ *ᵥ ·) hh)
    refine ⟨x, hx, ?_⟩
    change M *ᵥ (Nᵀ *ᵥ y) = _
    rw [mulVec_mulVec, ← hleft, ← mulVec_mulVec, he, mulVec_smul, hJ]
    congr 1
    simp only [x, mulVec_mulVec, Matrix.mul_assoc, hTN, Matrix.mul_one]

private theorem reduction (S : Finset P) (low : IsLowerSet (S : Set P))
    (f : P → ℂ) (nz : ∀ a, f a ≠ 0) (semi : ∀ a b, f (a ⊓ b) * f (a ⊔ b) = f a * f b)
    (hw : ∀ i, weights S (fun a ↦ (f a)⁻¹) i ≠ 0) (z : ℂ) :
    (∃ x : S → ℂ, x ≠ 0 ∧ meetM S f *ᵥ x = z • (joinM S f *ᵥ x)) ↔
      Module.End.HasEigenvalue (Matrix.toLin' (reduced S f)) z := by
  let R := diagonal (fun i : S ↦ f i.val)
  let r := diagonal (fun i : S ↦ (f i.val)⁻¹)
  let w := weights S (fun a ↦ (f a)⁻¹)
  let L := diagonal w
  let K := diagonal (fun i ↦ (w i)⁻¹)
  let T := R * E S
  let N := H S * r
  have cancel (d : S → ℂ) (h : ∀ i, d i ≠ 0) : diagonal d * diagonal (fun i ↦ (d i)⁻¹) = 1 := by
    rw [diagonal_mul_diagonal]; simp [h]
  have ht : T * N = 1 := by
    change R * E S * (H S * r) = 1
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (E S), EH S low, Matrix.one_mul]
    exact cancel _ (fun i ↦ nz i.val)
  apply transport _ _ T N L K _ ht (cancel _ hw) _ (reduce_eq S f nz semi) z
  have hmid : joinM S f = R * (meetM S (fun a ↦ (f a)⁻¹)) * R := by
    ext i j; simp only [R, Matrix.mul_diagonal, Matrix.diagonal_mul, meetM, joinM]
    field_simp [nz]; linear_combination semi i.val j.val
  rw [hmid, meet_factor S low, transpose_mul]; simp only [R, Matrix.diagonal_transpose,
    T, Matrix.mul_assoc, L, w]

variable [OrderBot P]
private theorem weight_interval (S : Finset P) (low : IsLowerSet (S : Set P)) (f : P → ℂ) (i : S) :
    weights S (fun a ↦ (f a)⁻¹) i = ∑ a ∈ Icc ⊥ i.val, mu ℂ a i.val / f a := by
  classical
  let u := fun a : P ↦ mu ℂ a i.val / f a
  calc
    _ = ∑ a ∈ S, u a := by
      rw [← Finset.sum_attach S u]; apply sum_congr rfl; intro a _; simp [H, u, div_eq_mul_inv]
    _ = _ := (Finset.sum_subset (s₁ := Icc ⊥ i.val) (s₂ := S)
      (fun a ha ↦ low (mem_Icc.mp ha).2 i.property) (fun a _ ha ↦ by
        have hn : ¬a ≤ i.val := fun h ↦ ha (mem_Icc.mpr ⟨bot_le, h⟩)
        simp [u, IncidenceAlgebra.apply_eq_zero_of_not_le hn])).symm

/-- **Möbius sums locate the generalized eigenvalues of a meet matrix relative to a join matrix.**

Let $S$ be a finite lower set in a locally finite lattice with bottom. Let $f$ be a nowhere-zero
complex function with $f(a\wedge b)f(a\vee b)=f(a)f(b)$. Assume that all Möbius weights
$w_i=\sum_{a\le i}\mu(a,i)/f(a)$ are nonzero for $i\in S$. Write $M_{ij}=f(i\wedge j)$ and
$J_{ij}=f(i\vee j)$, using the ambient join even when it lies outside $S$.

The equation $Mx=zJx$ has a nonzero solution exactly when $z$ is an eigenvalue of the matrix
$$B_{ij}=w_i^{-1}\sum_{a,b\in S}\frac{\mu(a,i)\mu(b,j)}{f(a\vee b)}.$$
In that case $z$ belongs to a closed disk with center $B_{ii}$ and radius
$\sum_{j\ne i}|B_{ij}|$ for some $i\in S$.

Source: P. Ilmonen and V. Kaarnioja, *Generalized eigenvalue problems for meet and join matrices
on semilattices*, Linear Algebra and its Applications 536 (2018), 250–273,
[DOI](https://doi.org/10.1016/j.laa.2017.09.023), read in
[arXiv:1705.05169v2](https://arxiv.org/pdf/1705.05169v2#page=8), Lemma 3.1, pp. 5–6,
Lemma 3.4, pp. 8–9, and Theorem 3.5(i), p. 9 (proof on p. 10). -/
public theorem generalized_eigenvalue_disks (S : Finset P) (low : IsLowerSet (S : Set P))
    (f : P → ℂ)
    (nz : ∀ a, f a ≠ 0) (semi : ∀ a b, f (a ⊓ b) * f (a ⊔ b) = f a * f b) :
    let w := fun i : S ↦ ∑ a ∈ Icc ⊥ i.val, mu ℂ a i.val / f a
    (∀ i, w i ≠ 0) → ∀ z : ℂ,
      let M : Matrix S S ℂ := fun i j ↦ f (i.val ⊓ j.val)
      let J : Matrix S S ℂ := fun i j ↦ f (i.val ⊔ j.val)
      let B : Matrix S S ℂ := fun i j ↦ (w i)⁻¹ * ∑ a : S, ∑ b : S,
        mu ℂ a.val i.val * mu ℂ b.val j.val / f (a.val ⊔ b.val)
      let pencil := ∃ x : S → ℂ, x ≠ 0 ∧ M *ᵥ x = z • (J *ᵥ x)
      (pencil ↔ Module.End.HasEigenvalue (Matrix.toLin' B) z) ∧
        (pencil → ∃ i : S, z ∈ Metric.closedBall (B i i) (∑ j ∈ univ.erase i, ‖B i j‖)) := by
  intro w hw z M J B pencil
  have h (i : S) : weights S (fun a ↦ (f a)⁻¹) i = w i := weight_interval S low f i
  have hB : reduced S f = B := by ext i j; simp only [reduced, h, B]
  have e := reduction S low f nz semi (fun i ↦ h i ▸ hw i) z
  rw [hB] at e
  exact ⟨e, fun hp ↦ eigenvalue_mem_ball (e.mp hp)⟩

end Matrix.MeetJoinPencil
