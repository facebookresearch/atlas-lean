/-
Copyright (c) 2025 Bhavik Mehta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bhavik Mehta, Gareth Ma

Attribution and modification notice (Apache License 2.0, Section 4): this file is adapted from
`SpherePacking/E8/Basic.lean` of `thefundamentaltheor3m/Sphere-Packing-Lean` at commit
5df95c5124ba691f0d377dbe8a54d6972276b0ef, licensed under the Apache License, Version 2.0
(https://www.apache.org/licenses/LICENSE-2.0). Changes made: ported to Lean 4.36 and Mathlib
v4.36.0; moved the declarations from the root, `Submodule` and `LinearMap` namespaces into the
`MathlibExt.Geometry.SpherePacking` namespace and renamed them accordingly (`Submodule.E8` is
`E8Submodule`, `E8.inn` is `E8Gram`, `E8Matrix_unimodular` is `det_E8Matrix`, `E8_integral_self` is
`exists_even_eq_dotProduct_self_of_mem_E8Submodule`); replaced `LinearMap.intCast` by Mathlib's
`LinearMap.compLeft` of `Int.castAddHom`.
-/
module

public import MathlibExt.Geometry.SpherePacking.Periodic

/-!
# The `E₈` lattice

The `E₈` lattice in `R⁸` (for a field `R` in which `2 ≠ 0`) is the set of vectors whose
coordinates are all integers or all in `ℤ + 1/2` and whose coordinate sum is even
(`E8Submodule`). In characteristic zero it is the `ℤ`-span of the rows of the unimodular matrix
`E8Matrix` (`span_E8Matrix`), and the squared norm of each of its vectors is an even integer
(`exists_even_eq_dotProduct_self_of_mem_E8Submodule`).

## References

* J. H. Conway and N. J. A. Sloane, *Sphere Packings, Lattices and Groups*, 3rd ed., Springer,
  1999, Chapter 4, §8.1.
* `thefundamentaltheor3m/Sphere-Packing-Lean`, `SpherePacking/E8/Basic.lean`.
-/

namespace MathlibExt.Geometry.SpherePacking

variable {R : Type*}

open Module InnerProductSpace RCLike

private lemma modEq_zsmul {α : Type*} [AddCommGroup α] {p a b : α} {n : ℤ}
    (h : a ≡ b [PMOD p]) : n • a ≡ n • b [PMOD p] := (h.zsmul (z := n)).of_zsmul

/-- The coefficientwise cast `(ι → ℤ) → (ι → R)`, Mathlib's `LinearMap.compLeft` of
`Int.castAddHom R`. -/
private abbrev intCastVec {ι : Type*} (R : Type*) [Ring R] : (ι → ℤ) →ₗ[ℤ] (ι → R) :=
  (Int.castAddHom R).toIntLinearMap.compLeft ι

@[simp] private lemma intCastVec_apply {ι : Type*} (R : Type*) [Ring R] (f : ι → ℤ) (i : ι) :
    intCastVec R f i = (f i : R) := rfl

/-- **The checkerboard lattice over $\mathbb{Z}$.** For $n \in \mathbb{N}$, the lattice
$D_n = \{v \in \mathbb{Z}^n : \sum_i v_i \in 2\mathbb{Z}\}$ of integer vectors with even coordinate
sum, as a $\mathbb{Z}$-submodule of $\mathbb{Z}^n$. -/
public def checkerboardLatticeInt (n : ℕ) : Submodule ℤ (Fin n → ℤ) where
  carrier := {v | ∑ i, v i ≡ 0 [PMOD 2]}
  add_mem' {a b} ha hb := by
    simpa [AddCommGroup.modEq_iff_intModEq, Pi.add_apply, Finset.sum_add_distrib] using ha.add hb
  zero_mem' := by simp
  smul_mem' c a ha := by simpa [Finset.mul_sum] using modEq_zsmul ha (n := c)

/-- **The checkerboard lattice in $R^n$.** For a ring $R$ and $n \in \mathbb{N}$, the
$\mathbb{Z}$-submodule of $R^n$ that is the image of
$D_n = \{v \in \mathbb{Z}^n : \sum_i v_i \in 2\mathbb{Z}\}$ (`checkerboardLatticeInt n`) under the
coordinatewise map $\mathbb{Z} \to R$. -/
public def checkerboardLattice (R : Type*) (n : ℕ) [Ring R] : Submodule ℤ (Fin n → R) :=
  (checkerboardLatticeInt n).map (intCastVec R)

/-- **Coordinates of the checkerboard lattice.** For a ring $R$ of characteristic zero and
$n \in \mathbb{N}$, the checkerboard lattice $D_n \subseteq R^n$ (`checkerboardLattice R n`) is the
set of vectors $v = (v_i)_{i < n} \in R^n$ such that every $v_i$ is (the image of) an integer and
$\sum_i v_i = 2k$ for some integer $k$. -/
public lemma coe_checkerboardLattice (R : Type*) (n : ℕ) [Ring R] [CharZero R] :
    (checkerboardLattice R n : Set (Fin n → R)) =
    {v | (∀ i, ∃ n : ℤ, (n : R) = v i) ∧ ∑ i, v i ≡ 0 [PMOD 2]} := by
  ext v
  simp only [checkerboardLattice, Submodule.map_coe, Set.mem_image, SetLike.mem_coe,
    Set.mem_ofPred_eq]
  refine ⟨fun ⟨f, hf, hfv⟩ => hfv ▸ ⟨fun i ↦ ⟨f i, by simp⟩, ?_⟩, fun ⟨hv, hv'⟩ => ?_⟩
  · simpa [Int.cast_sum] using
      (by simpa [checkerboardLatticeInt] using hf : (∑ i, f i : ℤ) ≡ 0 [PMOD 2]).intCast (G := R)
  choose w hw using hv
  refine ⟨w, ?_, by ext i; simpa using hw i⟩
  simpa [checkerboardLatticeInt] using (AddCommGroup.intCast_modEq_intCast' (G := R)
    (a := ∑ i, w i) (b := 0) (n := 2)).1 (by simpa [← hw, Int.cast_sum] using hv')

/-- For a ring $R$ of characteristic zero, $n \in \mathbb{N}$ and $v = (v_i)_{i < n} \in R^n$, $v$
lies in the checkerboard lattice $D_n \subseteq R^n$ (`checkerboardLattice R n`) if and only if
every $v_i$ is (the image of) an integer and $\sum_i v_i = 2k$ for some integer $k$. -/
public lemma mem_checkerboardLattice {R : Type*} [Ring R] [CharZero R] (n : ℕ) {v : Fin n → R} :
    v ∈ checkerboardLattice R n ↔
      (∀ i, ∃ n : ℤ, (n : R) = v i) ∧ ∑ i, v i ≡ 0 [PMOD 2] := by
  simp [← SetLike.mem_coe, coe_checkerboardLattice]

/-- **The $E_8$ lattice.** For a field $R$ in which $2 \ne 0$, the $\mathbb{Z}$-submodule of $R^8$
of the vectors $v = (v_0, \dots, v_7)$ such that either every $v_i$ is (the image of) an integer or
every $2 v_i$ is (the image of) an odd integer, and $\sum_i v_i = 2k$ for some integer $k$. -/
public noncomputable def E8Submodule (R : Type*) [Field R] [NeZero (2 : R)] :
    Submodule ℤ (Fin 8 → R) where
  carrier :=
    {v | ((∀ i, ∃ n : ℤ, n = v i) ∨ (∀ i, ∃ n : ℤ, Odd n ∧ n = 2 • v i)) ∧ ∑ i, v i ≡ 0 [PMOD 2]}
  add_mem' := by
    simp only [Set.mem_ofPred_eq, and_imp, nsmul_eq_mul, Nat.cast_ofNat, Pi.add_apply]
    rintro a b ha has hb hbs
    refine ⟨?_, by simpa [Finset.sum_add_distrib] using
      ((has.add_right _).trans (hbs.add_left _)).trans (by simp)⟩
    obtain ha | ha := ha
    · refine hb.imp (fun hb i => ?_) (fun hb i => ?_) <;> obtain ⟨a', ha⟩ := ha i
      · exact let ⟨b', hb⟩ := hb i; ⟨a' + b', by simp [ha, hb]⟩
      exact let ⟨b', hb', hb⟩ := hb i
        ⟨2 * a' + b', Even.add_odd (by simp) hb', by simp [← ha, ← hb, mul_add]⟩
    refine hb.symm.imp (fun hb i => ?_) (fun hb i => ?_) <;> obtain ⟨a', ha', ha⟩ := ha i
    · obtain ⟨b', hb', hb⟩ := hb i
      exact ⟨(a' + b') / 2, by
        rw [Int.cast_div ((even_iff_two_dvd ..).1 (ha'.add_odd hb')) (by simpa using NeZero.ne 2),
          Int.cast_add, add_div (K := R), ha, hb, Int.cast_ofNat,
          mul_div_cancel_left₀ _ (NeZero.ne 2), mul_div_cancel_left₀ _ (NeZero.ne _)]⟩
    exact let ⟨b', hb⟩ := hb i
      ⟨a' + 2 * b', ha'.add_even (by simp), by simp [ha, hb, mul_add]⟩
  zero_mem' := ⟨.inl fun _ => ⟨0, by simp⟩, by simp⟩
  smul_mem' := by
    simp only [nsmul_eq_mul, Nat.cast_ofNat, Set.mem_ofPred_eq, zsmul_eq_mul, Pi.mul_apply,
      Pi.intCast_apply, and_imp]
    refine fun c a ha has => ⟨?_, by
      simpa [zsmul_eq_mul, Finset.mul_sum] using modEq_zsmul has (n := c)⟩
    rcases ha with ha | ha
    · exact .inl fun i ↦ let ⟨a, ha⟩ := ha i; ⟨c * a, by simp [← ha, Int.cast_mul]⟩
    rcases c.even_or_odd with ⟨c, rfl⟩ | hc
    · exact .inl fun i ↦ let ⟨j, hj, hj'⟩ := ha i
        ⟨c * j, by rw [Int.cast_mul, hj', Int.cast_add]; ring⟩
    exact .inr fun i ↦ let ⟨j, hj, hj'⟩ := ha i
      ⟨c * j, by simp [hc, hj, hj', mul_left_comm]⟩

lemma mem_E8Submodule {R : Type*} [Field R] [NeZero (2 : R)] {v : Fin 8 → R} :
    v ∈ E8Submodule R ↔ ((∀ i, ∃ n : ℤ, n = v i) ∨ (∀ i, ∃ n : ℤ, Odd n ∧ n = 2 • v i))
      ∧ ∑ i, v i ≡ 0 [PMOD 2] := Iff.rfl

lemma mem_E8Submodule' {R : Type*} [Field R] [NeZero (2 : R)] {v : Fin 8 → R} :
    v ∈ E8Submodule R ↔ ((∀ i, ∃ n : ℤ, n = v i) ∨ (∀ i, ∃ n : ℤ, n + 2⁻¹ = v i))
      ∧ ∑ i, v i ≡ 0 [PMOD 2] := by
  rw [mem_E8Submodule]
  suffices ∀ i, (∃ n : ℤ, Odd n ∧ n = 2 • v i) ↔ (∃ n : ℤ, n + 2⁻¹ = v i) by simp_rw [this]
  exact fun i => ⟨fun ⟨_, ⟨k, rfl⟩, hn'⟩ => ⟨k, by
    simp only [Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_one, nsmul_eq_mul,
      Nat.cast_ofNat] at hn'
    linear_combination 2⁻¹ * hn' - (k - v i) * inv_mul_cancel₀ (NeZero.ne (2 : R))⟩,
    fun ⟨k, hk⟩ => ⟨2 * k + 1, by simp, by rw [← hk]; simp [NeZero.ne]⟩⟩

theorem E8Submodule_eq_sup (R : Type*) [Field R] [CharZero R] :
    E8Submodule R = (checkerboardLattice R 8 ⊔ Submodule.span ℤ {fun _ ↦ (2⁻¹ : R)}) := by
  refine le_antisymm (fun x => ?_) (sup_le
    (fun v hv ↦ by simp [mem_E8Submodule, (mem_checkerboardLattice (R := R) (n := 8)).1 hv])
    (Submodule.span_le.2 <| by
      simpa [mem_E8Submodule, show (8 * 2⁻¹ : R) = (2 : ℤ) • 2 by norm_num] using
        AddCommGroup.zsmul_modEq_zero (p := (2 : R)) 2))
  rw [mem_E8Submodule]
  rintro ⟨hx | hx, hx'⟩
  · exact Submodule.mem_sup_left ((mem_checkerboardLattice (R := R) (n := 8)).2 ⟨hx, hx'⟩)
  simp only [Odd] at hx
  choose y hy hy' using hx
  choose z hz using hy
  simp only [hz, Int.cast_add, Int.cast_mul, Int.cast_one, Int.cast_ofNat] at *
  rw [show (checkerboardLattice R 8 : Submodule ℤ (Fin 8 → R)) =
      Submodule.span ℤ (checkerboardLattice R 8) by simp,
    sup_comm, ← Submodule.span_insert, Submodule.mem_span_insert, Submodule.span_eq]
  refine ⟨1, intCastVec R z, ?_, by
    ext i; rw [Pi.add_apply, intCastVec_apply, Pi.smul_apply, one_smul]
    linear_combination - 2⁻¹ * hy' i⟩
  rw [← SetLike.mem_coe, coe_checkerboardLattice]
  simp_rw [show ∀ i, x i = z i + 2⁻¹ from fun i => by linear_combination - 2⁻¹ * hy' i,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_ofNat, show (8 : R) * 2⁻¹ = 2 • 2 by norm_num] at hx'
  exact ⟨by simp, by simpa using (AddCommGroup.add_nsmul_modEq _).symm.trans hx'⟩

/-- **A generator matrix of $E_8$.** For a field $R$, the $8 \times 8$ matrix over $R$ whose rows,
in order, are $2 e_0$, the six vectors $e_i - e_{i-1}$ for $1 \le i \le 6$, and
$(2^{-1}, \dots, 2^{-1})$, where $e_0, \dots, e_7$ is the standard basis of $R^8$. -/
@[expose] public def E8Matrix (R : Type*) [Field R] : Matrix (Fin 8) (Fin 8) R :=
  !![2, 0, 0, 0, 0, 0, 0, 0; -1, 1, 0, 0, 0, 0, 0, 0;
     0, -1, 1, 0, 0, 0, 0, 0; 0, 0, -1, 1, 0, 0, 0, 0;
     0, 0, 0, -1, 1, 0, 0, 0; 0, 0, 0, 0, -1, 1, 0, 0;
     0, 0, 0, 0, 0, -1, 1, 0; 2⁻¹, 2⁻¹, 2⁻¹, 2⁻¹, 2⁻¹, 2⁻¹, 2⁻¹, 2⁻¹]

/-- For a field $R$ of characteristic zero, every row of the matrix `E8Matrix R` lies in the $E_8$
lattice in $R^8$ (`E8Submodule R`). -/
public lemma E8Matrix_row_mem_E8 [Field R] [CharZero R] :
    ∀ i, (E8Matrix R).row i ∈ E8Submodule R := by
  rw [E8Submodule_eq_sup, Fin.forall_fin_succ']
  refine ⟨fun i => Submodule.mem_sup_left ?_, Submodule.mem_sup_right <| Submodule.subset_span <| by
    simp [E8Matrix, Fin.reduceLast, Matrix.cons_val, funext_iff,
      Fin.forall_fin_succ]⟩
  revert i
  simp [Fin.forall_fin_succ, E8Matrix, mem_checkerboardLattice, Fin.sum_univ_eight,
    show ∃ n : ℤ, (n : R) = 2 from ⟨2, by simp⟩, show ∃ n : ℤ, (n : R) = -1 from ⟨-1, by simp⟩]

lemma E8Matrix_eq_cast (R : Type*) [Field R] [CharZero R] :
    E8Matrix R = (E8Matrix ℚ).map (Rat.castHom R) := by
  rw [← Matrix.ext_iff]; norm_num [Fin.forall_fin_succ, E8Matrix]

/-- For a field $R$ in which $2 \ne 0$, the matrix `E8Matrix R` has determinant $1$. -/
public theorem det_E8Matrix (R : Type*) [Field R] [NeZero (2 : R)] :
    (E8Matrix R).det = 1 := by
  rw [Matrix.det_of_isLowerTriangular _ (by
    simp [Matrix.IsLowerTriangular, Matrix.BlockTriangular, E8Matrix, Fin.forall_fin_succ])]
  simp [E8Matrix, Fin.prod_univ_eight, NeZero.ne (2 : R)]

private lemma E8Matrix_is_basis (R : Type*) [Field R] [NeZero (2 : R)] :
    LinearIndependent R (E8Matrix R).row ∧
    Submodule.span R (Set.range (E8Matrix R).row) = ⊤ := by
  rw [Module.Basis.is_basis_iff_det (Pi.basisFun _ _), Pi.basisFun_det]
  have h := det_E8Matrix R
  rw [Matrix.det] at h
  rw [show (E8Matrix R).row = E8Matrix R from rfl, h]
  exact isUnit_one

/-- For a field $R$ in which $2 \ne 0$, the rows of the matrix `E8Matrix R` are linearly independent
over $R$. -/
public lemma linearIndependent_E8Matrix (R : Type*) [Field R] [NeZero (2 : R)] :
    LinearIndependent R (E8Matrix R).row := (E8Matrix_is_basis _).1

/-- For a field $R$ in which $2 \ne 0$, the rows of the matrix `E8Matrix R` span $R^8$ over $R$. -/
public lemma span_E8Matrix_eq_top (R : Type*) [Field R] [NeZero (2 : R)] :
    Submodule.span R (Set.range (E8Matrix R).row) = ⊤ := (E8Matrix_is_basis _).2

/-- For a field $R$ in which $2 \ne 0$, the basis of $R^8$ over $R$ formed by the rows of the matrix
`E8Matrix R`. -/
@[expose] public noncomputable def E8Basis (R : Type*) [Field R] [NeZero (2 : R)] :
    Basis (Fin 8) R (Fin 8 → R) :=
  Basis.mk (linearIndependent_E8Matrix R) (span_E8Matrix_eq_top R).ge

/-- For a field $R$ in which $2 \ne 0$ and $i \in \{0, \dots, 7\}$, the $i$-th vector of the basis
`E8Basis R` is the $i$-th row of `E8Matrix R`. -/
public lemma E8Basis_apply [Field R] [NeZero (2 : R)] (i : Fin 8) :
    E8Basis R i = (E8Matrix R).row i := by rw [E8Basis, Basis.coe_mk]

/-- For a field $R$ of characteristic zero, the $8 \times 8$ matrix whose $i$-th row is the $i$-th
vector of the basis `E8Basis R` is `E8Matrix R`. -/
public lemma of_E8Basis_eq_E8Matrix [Field R] [CharZero R] :
    Matrix.of (E8Basis R) = E8Matrix R := by
  ext; simp [E8Basis_apply]

/-- For a field $R$ of characteristic zero, the set of rows of the matrix `E8Matrix R` is contained
in the $E_8$ lattice in $R^8$ (`E8Submodule R`). -/
public theorem range_E8Matrix_row_subset (R : Type*) [Field R] [CharZero R] :
    Set.range (E8Matrix R).row ⊆ E8Submodule R :=
  Set.range_subset_iff.2 (E8Matrix_row_mem_E8 (R := R))

def E8Inverse (R : Type*) [Field R] [NeZero (2 : R)] : Matrix (Fin 8) (Fin 8) R :=
  !![2⁻¹, 0, 0, 0, 0, 0, 0, 0; 2⁻¹, 1, 0, 0, 0, 0, 0, 0;
     2⁻¹, 1, 1, 0, 0, 0, 0, 0; 2⁻¹, 1, 1, 1, 0, 0, 0, 0;
     2⁻¹, 1, 1, 1, 1, 0, 0, 0; 2⁻¹, 1, 1, 1, 1, 1, 0, 0;
     2⁻¹, 1, 1, 1, 1, 1, 1, 0; -7 * 2⁻¹, -6, -5, -4, -3, -2, -1, 2]

lemma exists_cast_eq_vecMul_E8Inverse {R : Type*} [Field R] [CharZero R]
    (v : Fin 8 → R) (hv : v ∈ E8Submodule R) :
    ∃ c : Fin 8 → ℤ, intCastVec R c = Matrix.vecMul v (E8Inverse R) := by
  set c' := Matrix.vecMul v (E8Inverse R)
  have aux (w : Fin 8 → ℤ) (hw : ∑ i, w i = 0) (k : Fin 8)
      (hk : c' k = ∑ i, v i * w i := by
        simp [c', Matrix.vecMul_eq_sum, Fin.sum_univ_eight, E8Inverse]) :
      ∃ n : ℤ, (n : R) = c' k := by
    obtain ⟨hv' | hv', _⟩ := mem_E8Submodule'.1 hv <;> choose v' hv' using hv'
    exacts [⟨∑ i, v' i * w i, by simp [hk, ← hv', Int.cast_sum, Int.cast_mul]⟩,
      ⟨∑ i, v' i * w i, by simp [hk, ← hv', add_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
        Int.cast_sum, Int.cast_mul, show (∑ i, (w i : R)) = 0 from by exact_mod_cast hw]⟩]
  obtain ⟨c0, hc0⟩ : ∃ n : ℤ, (n : R) = c' 0 := by
    have h0' : c' 0 = (∑ i, v i) * 2⁻¹ - 4 * v 7 := by
      simp [c', Matrix.vecMul_eq_sum, Fin.sum_univ_eight, E8Inverse]; ring
    obtain ⟨h0, h1⟩ := mem_E8Submodule.1 hv
    obtain ⟨a, ha⟩ := AddCommGroup.modEq_iff_zsmul'.1 h1.symm
    rw [(by simpa [sub_zero, zsmul_eq_mul] using ha : ∑ i, v i = a * 2),
      mul_inv_cancel_right₀ (NeZero.ne 2)] at h0'
    obtain h0 | h0 := h0 <;> obtain ⟨n, hn⟩ := h0 7
    exacts [⟨a - 4 * n, by simp [hn, h0']⟩,
      ⟨a - 2 * n, by norm_num [hn, h0', mul_add, add_comm, ← mul_assoc]⟩]
  obtain ⟨c7, hc7⟩ : ∃ n : ℤ, (n : R) = c' 7 := by
    have hc7' : c' 7 = 2 * v 7 := by
      simp [c', Matrix.vecMul_eq_sum, Fin.sum_univ_eight, E8Inverse, mul_comm]
    obtain ⟨h0 | h0, _⟩ := mem_E8Submodule'.1 hv <;> obtain ⟨n, hn⟩ := h0 7
    exacts [⟨2 * n, by simp [hn, hc7']⟩, ⟨2 * n + 1, by simp [← hn, hc7', mul_add]⟩]
  obtain ⟨c1, hc1⟩ := aux ![0, 1, 1, 1, 1, 1, 1, -6] rfl 1
  obtain ⟨c2, hc2⟩ := aux ![0, 0, 1, 1, 1, 1, 1, -5] rfl 2
  obtain ⟨c3, hc3⟩ := aux ![0, 0, 0, 1, 1, 1, 1, -4] rfl 3
  obtain ⟨c4, hc4⟩ := aux ![0, 0, 0, 0, 1, 1, 1, -3] rfl 4
  obtain ⟨c5, hc5⟩ := aux ![0, 0, 0, 0, 0, 1, 1, -2] rfl 5
  obtain ⟨c6, hc6⟩ := aux ![0, 0, 0, 0, 0, 0, 1, -1] rfl 6
  exact ⟨![c0, c1, c2, c3, c4, c5, c6, c7], by rw [funext_iff]; simp [Fin.forall_fin_succ, *]⟩

/-- **A $\mathbb{Z}$-basis of $E_8$.** For a field $R$ of characteristic zero, the $E_8$ lattice in
$R^8$ (`E8Submodule R`) is the $\mathbb{Z}$-span of the rows of the matrix `E8Matrix R`. -/
public theorem span_E8Matrix (R : Type*) [Field R] [CharZero R] :
    Submodule.span ℤ (Set.range (E8Matrix R).row) = E8Submodule R := by
  refine Submodule.span_eq_of_le _ (range_E8Matrix_row_subset R) fun v hv ↦ ?_
  rw [Submodule.mem_span_range_iff_exists_fun]
  obtain ⟨c, hc⟩ := exists_cast_eq_vecMul_E8Inverse v hv
  exact ⟨c, by
    simpa [Matrix.vecMul_eq_sum, Matrix.row, intCastVec_apply, Int.cast_smul_eq_zsmul] using
      show Matrix.vecMul (intCastVec R c) (E8Matrix R) = v by
        rw [hc, Matrix.vecMul_vecMul, show E8Inverse R * E8Matrix R = 1 by
          rw [E8Matrix_eq_cast, show E8Inverse R = (E8Inverse ℚ).map (Rat.castHom R) by
              rw [← Matrix.ext_iff]; norm_num [Fin.forall_fin_succ, E8Inverse],
            ← Matrix.map_mul, show E8Inverse ℚ * E8Matrix ℚ = 1 by decide +kernel]; simp]
        simp⟩

def E8Gram : Matrix (Fin 8) (Fin 8) ℤ :=
  !![4, -2, 0, 0, 0, 0, 0, 1; -2, 2, -1, 0, 0, 0, 0, 0;
     0, -1, 2, -1, 0, 0, 0, 0; 0, 0, -1, 2, -1, 0, 0, 0;
     0, 0, 0, -1, 2, -1, 0, 0; 0, 0, 0, 0, -1, 2, -1, 0;
     0, 0, 0, 0, 0, -1, 2, 0; 1, 0, 0, 0, 0, 0, 0, 2]

lemma dotProduct_eq_inn {R : Type*} [Field R] [CharZero R] (i j : Fin 8) :
    (E8Matrix R).row i ⬝ᵥ (E8Matrix R).row j = E8Gram i j := by
  simpa [Matrix.mul_apply', Matrix.col_transpose, Matrix.row] using congrArg (· i j)
    (show E8Matrix R * (E8Matrix R).transpose = E8Gram.map (↑) by
      rw [E8Matrix_eq_cast, ← Matrix.transpose_map, ← Matrix.map_mul,
        show E8Matrix ℚ * (E8Matrix ℚ).transpose = E8Gram.map (↑) by decide +kernel,
        Matrix.map_map]; ext; simp)

/-- **The $E_8$ lattice is even.** For a field $R$ of characteristic zero and every vector $v$ of
the $E_8$ lattice in $R^8$ (`E8Submodule R`), the dot product $v \cdot v = \sum_i v_i^2$ is (the
image of) an even integer. -/
public theorem exists_even_eq_dotProduct_self_of_mem_E8Submodule {R : Type*} [Field R]
    [CharZero R] (v : Fin 8 → R) (hv : v ∈ E8Submodule R) : ∃ z : ℤ, Even z ∧ z = v ⬝ᵥ v := by
  rw [← span_E8Matrix, Submodule.mem_span_range_iff_exists_fun] at hv
  obtain ⟨c, rfl⟩ := hv
  simp_rw [sum_dotProduct, dotProduct_sum, dotProduct_smul, smul_dotProduct, dotProduct_eq_inn,
    zsmul_eq_mul]
  norm_cast
  simp only [exists_eq_right, E8Gram, Fin.sum_univ_eight, Matrix.of_apply, Matrix.cons_val, mul_neg,
    mul_zero, add_zero, mul_one, zero_add]
  ring_nf; simp [show Even (4 : ℤ) from ⟨2, rfl⟩, parity_simps]

end MathlibExt.Geometry.SpherePacking
