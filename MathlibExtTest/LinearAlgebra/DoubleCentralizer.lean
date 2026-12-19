/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.DoubleCentralizer
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.FinCases
import Mathlib.RingTheory.Adjoin.Polynomial.Basic

open Polynomial

namespace RepeatedQuadraticBicommutant

open Polynomial

noncomputable section

/-- The polynomial defining a copy of the quadratic module. -/
private abbrev f : ℚ[X] := X ^ 2 + C 1

private abbrev Q := AdjoinRoot f
private abbrev V := Q × Q
private abbrev E := Module.End ℚ V

/-- Multiplication by the class of `X`. -/
private def T : Module.End ℚ Q := Algebra.lmul ℚ Q (AdjoinRoot.root f)

/-- The repeated operator. -/
private def A : E := T.prodMap T

private abbrev commutant : Subalgebra ℚ E := Subalgebra.centralizer ℚ {A}
private abbrev bicommutant : Subalgebra ℚ E := Subalgebra.centralizer ℚ (commutant : Set E)

/-- Projection onto the first summand, as an endomorphism. -/
private def proj : E := (LinearMap.inl ℚ Q Q).comp (LinearMap.fst ℚ Q Q)

/-- The coordinate interchange. -/
private def swap : E := (LinearEquiv.prodComm ℚ Q Q).toLinearMap

private lemma mem_commutant {S : E} : S ∈ commutant ↔ A * S = S * A := by
  simp [commutant, Subalgebra.mem_centralizer_iff]

private theorem proj_mem_commutant : proj ∈ commutant := by
  apply mem_commutant.mpr
  apply LinearMap.ext
  intro x
  change (T x.1, T 0) = (T x.1, 0)
  rw [map_zero]

private theorem swap_mem_commutant : swap ∈ commutant := mem_commutant.mpr rfl

private theorem proj_notMem_bicommutant : proj ∉ bicommutant := by
  have : Nontrivial Q := AdjoinRoot.nontrivial f (by
    rw [degree_X_pow_add_C (by decide : 0 < 2)]
    decide)
  intro h
  have he := LinearMap.congr_fun (h swap swap_mem_commutant) ((1, 0) : V)
  exact one_ne_zero (congrArg Prod.snd he : (1 : Q) = 0)

private lemma linear_aeval (u v : ℚ) :
    aeval A (C v * X + C u) = u • (1 : E) + v • A := by
  rw [map_add, map_mul, aeval_X, aeval_C, aeval_C, ← Algebra.smul_def,
    Algebra.algebraMap_eq_smul_one, add_comm]

private lemma recover (p : ℚ[X]) (hp : p.natDegree < 2) :
    AdjoinRoot.modByMonicHom (monic_X_pow_add_C 1 (by decide : 2 ≠ 0))
      ((aeval A p ((1, 0) : V)).1) = p := by
  have he : (aeval A p ((1, 0) : V)).1 = AdjoinRoot.mk f p := by
    obtain ⟨v, u, rfl⟩ := exists_eq_X_add_C_of_natDegree_le_one (p := p) (by omega)
    rw [linear_aeval, map_add, map_mul]
    change u • (1 : Q) + v • (AdjoinRoot.root f * 1) =
      algebraMap ℚ Q v * AdjoinRoot.root f + algebraMap ℚ Q u
    simp [Algebra.smul_def, add_comm]
  rw [he, AdjoinRoot.modByMonicHom_mk]
  apply (modByMonic_eq_self_iff (monic_X_pow_add_C _ (by decide : 2 ≠ 0))).mpr
  rw [degree_X_pow_add_C (by decide : 0 < 2)]
  exact p.degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr hp)


-- The full algebra contains a nonpolynomial map commuting with the repeated operator.
example : proj ∈ commutant ∧ proj ∉ Algebra.adjoin ℚ {A} := by
  let _ : FiniteDimensional ℚ Q :=
    (monic_X_pow_add_C (1 : ℚ) (n := 2) (by decide)).finite_adjoinRoot
  refine ⟨proj_mem_commutant, ?_⟩
  rw [← Module.End.centralizer_centralizer_singleton_eq_adjoin A]
  exact proj_notMem_bicommutant

-- The theorem yields a polynomial without increasing the base field, and reduction modulo
-- the nonsplit quadratic yields its unique representative of degree less than two.
example (S : E) : S ∈ bicommutant ↔ ∃! p : ℚ[X], p.natDegree < 2 ∧ aeval A p = S := by
  let hm : f.Monic := monic_X_pow_add_C 1 (by decide)
  let _ : FiniteDimensional ℚ Q := hm.finite_adjoinRoot
  have hf : aeval A f = 0 := by
    apply LinearMap.ext
    intro x
    simp only [f, map_add, map_pow, aeval_X, map_one]
    have hz : AdjoinRoot.root f ^ 2 + 1 = 0 := by
      calc
        _ = AdjoinRoot.mk f f := by rw [show f = X ^ 2 + C 1 from rfl, map_add, map_pow]; rfl
        _ = 0 := AdjoinRoot.mk_self
    have hx (w : Q) : AdjoinRoot.root f * (AdjoinRoot.root f * w) + w = 0 := by
      simpa only [add_mul, one_mul, sq, mul_assoc, zero_mul] using congrArg (· * w) hz
    exact Prod.ext (hx x.1) (hx x.2)
  change S ∈ Subalgebra.centralizer ℚ (Subalgebra.centralizer ℚ {A} : Set E) ↔ _
  rw [Module.End.centralizer_centralizer_singleton_eq_adjoin,
    Algebra.adjoin_singleton_eq_range_aeval]
  constructor
  · rintro ⟨p, rfl⟩
    let r := p %ₘ f
    have hr : r.natDegree < 2 := by
      simpa [r, f] using natDegree_modByMonic_lt p hm (X_pow_add_C_ne_one (by decide) _)
    have he : aeval A r = aeval A p := aeval_modByMonic_eq_self_of_root hf
    refine ⟨r, ⟨hr, he⟩, ?_⟩
    rintro q ⟨hq, h⟩
    change aeval A q = aeval A p at h
    rw [← recover q hq, ← recover r hr, h, he]
  · rintro ⟨p, ⟨_, hp⟩, _⟩
    exact ⟨p, hp⟩

end

end RepeatedQuadraticBicommutant

-- The ordinary square-matrix formulation over the original field.
private theorem matrix_iff {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    (M S : Matrix ι ι K) :
    (∀ B : Matrix ι ι K, M * B = B * M → B * S = S * B) ↔ ∃ p : K[X], aeval M p = S := by
  let E := Matrix.toLinAlgEquiv' (R := K) (n := ι)
  have hmem : E S ∈ Subalgebra.centralizer K (Subalgebra.centralizer K {E M} : Set _) ↔
      ∀ B : Matrix ι ι K, M * B = B * M → B * S = S * B := by
    simp only [Subalgebra.mem_centralizer_iff, SetLike.mem_coe, Set.forall_mem_singleton]
    constructor
    · intro h B hB
      apply E.injective
      simpa only [map_mul] using h (E B) (by simpa only [map_mul] using congrArg E hB)
    · intro h B hB
      obtain ⟨C, rfl⟩ := E.surjective B
      have hc : M * C = C * M := E.injective (by simpa only [map_mul] using hB)
      simpa only [map_mul] using congrArg E (h C hc)
  rw [← hmem, Module.End.centralizer_centralizer_singleton_eq_adjoin,
    Algebra.adjoin_singleton_eq_range_aeval]
  change (∃ p : K[X], aeval (E M) p = E S) ↔ _
  simp only [aeval_algHom_apply, E.injective.eq_iff]

-- Over F₂ one really must test all commuting matrices, not just the invertible ones.
-- For diag(0,1) the only invertible commuting matrix is the identity.
private abbrev Mat₂ := Matrix (Fin 2) (Fin 2) (ZMod 2)
private def diag01 : Mat₂ := !![0, 0; 0, 1]
private def offDiag : Mat₂ := !![0, 1; 0, 0]

example : (∀ B : Mat₂, IsUnit B → diag01 * B = B * diag01 → B * offDiag = offDiag * B) ∧
    ¬ ∃ p : (ZMod 2)[X], aeval diag01 p = offDiag := by
  constructor
  · intro B hB hcomm
    have hdet : B.det ≠ 0 := (hB.map Matrix.detMonoidHom).ne_zero
    have h01 := congrArg (fun C : Mat₂ => C 0 1) hcomm
    have h10 := congrArg (fun C : Mat₂ => C 1 0) hcomm
    simp [diag01, Matrix.mul_apply, Fin.sum_univ_two] at h01 h10
    replace h01 : B 0 1 = 0 := h01.symm
    have h11 : B 1 1 ≠ 0 := by intro h; simp [Matrix.det_fin_two, h, h01] at hdet
    have h00 : B 0 0 ≠ 0 := by intro h; simp [Matrix.det_fin_two, h, h01] at hdet
    have one_of_ne_zero : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
    have he : B = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [h01, h10, one_of_ne_zero _ h11, one_of_ne_zero _ h00]
    simp [he]
  · intro hp
    have h := (matrix_iff diag01 offDiag).mpr hp diag01 rfl
    have hh := congrArg (fun C : Mat₂ => C 0 1) h
    simp [diag01, offDiag, Matrix.mul_apply, Fin.sum_univ_two] at hh
