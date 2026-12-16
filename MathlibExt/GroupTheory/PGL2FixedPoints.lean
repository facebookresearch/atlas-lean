/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.LinearAlgebra.Eigenspace.Semisimple
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective
public import Mathlib.LinearAlgebra.Projectivization.Action
import Mathlib.GroupTheory.GroupAction.CardCommute
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Fixed points of elements of `PGL₂` on the projective line

Facts shared by the classifications of finite subgroups of `PGL₂` through their action on
the projective line: points in one orbit have stabilizers of the same size, a counting bound
for actions whose stabilizers are all nontrivial, the eigenvalues and eigenspaces of an
endomorphism that is not a scalar, and the eigenvectors that represent the points fixed by an
element of `PGL₂`.
-/

namespace MetaMathlibExt.PGL2FixedPoints

@[expose] public section

/-- Two points in the same orbit have stabilizers of the same cardinality. -/
lemma card_stabilizer_eq_of_quotient_eq
    {G X : Type*} [Group G] [MulAction G X] (u v : X)
    (huv : Quotient.mk'' u = (Quotient.mk'' v : MulAction.orbitRel.Quotient G X)) :
    Nat.card (MulAction.stabilizer G u) = Nat.card (MulAction.stabilizer G v) := by
  obtain ⟨g, hg⟩ := Quotient.exact huv
  rw [← hg, MulAction.stabilizer_smul_eq_stabilizer_map_conj]
  exact Nat.card_congr
    (Subgroup.equivMapOfInjective (MulAction.stabilizer G v)
      (MulAut.conj g).toMonoidHom (MulAut.conj g).injective).symm

/-- If a finite group `G` acts on a finite type `X` and the stabilizer of every point is
nontrivial, then `2 * Nat.card X` is at most the number of orbits times `Nat.card G`. -/
lemma two_mul_card_le_orbits_mul_card
    (G X : Type*) [Group G] [MulAction G X] [Finite G] [Finite X]
    (hnontrivial : ∀ x : X, Nontrivial (MulAction.stabilizer G x)) :
    2 * Nat.card X ≤ Nat.card (MulAction.orbitRel.Quotient G X) * Nat.card G := by
  classical
  let _ := Fintype.ofFinite G
  let _ := Fintype.ofFinite X
  let _ := Fintype.ofFinite (MulAction.orbitRel.Quotient G X)
  let _ : (x : X) → Fintype (MulAction.stabilizer G x) :=
    fun x => Fintype.ofFinite (MulAction.stabilizer G x)
  simp only [Nat.card_eq_fintype_card]
  rw [MulAction.card_eq_sum_card_group_div_card_stabilizer G X]
  rw [Finset.mul_sum]
  calc
    ∑ ω : MulAction.orbitRel.Quotient G X,
        2 * (Fintype.card G / Fintype.card (MulAction.stabilizer G ω.out)) ≤
        ∑ _ω : MulAction.orbitRel.Quotient G X, Fintype.card G := by
      apply Finset.sum_le_sum
      intro ω _
      have he : 2 ≤ Fintype.card (MulAction.stabilizer G ω.out) := by
        have := Fintype.one_lt_card_iff_nontrivial.mpr (hnontrivial ω.out)
        omega
      have hdvd : Fintype.card (MulAction.stabilizer G ω.out) ∣ Fintype.card G := by
        simpa only [Nat.card_eq_fintype_card] using
          Subgroup.card_subgroup_dvd_card (MulAction.stabilizer G ω.out)
      calc
        2 * (Fintype.card G / Fintype.card (MulAction.stabilizer G ω.out)) ≤
            Fintype.card (MulAction.stabilizer G ω.out) *
              (Fintype.card G / Fintype.card (MulAction.stabilizer G ω.out)) :=
          Nat.mul_le_mul_right _ he
        _ = Fintype.card G := by
          rw [mul_comm, Nat.div_mul_cancel hdvd]
    _ = Fintype.card (MulAction.orbitRel.Quotient G X) * Fintype.card G := by simp

/-- A semisimple endomorphism of a nontrivial finite-dimensional vector space over an
algebraically closed field that is not a scalar multiple of the identity has two distinct
eigenvalues. -/
lemma exists_two_eigenvalues
    {F V : Type*} [Field F] [IsAlgClosed F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] [Nontrivial V] (f : Module.End F V)
    (hf : f.IsSemisimple) (hnonscalar : ∀ a : F, f ≠ a • 1) :
    ∃ a b : F, a ≠ b ∧ f.HasEigenvalue a ∧ f.HasEigenvalue b := by
  obtain ⟨a, ha⟩ := Module.End.exists_eigenvalue f
  by_cases hex : ∃ b : F, b ≠ a ∧ f.HasEigenvalue b
  · obtain ⟨b, hba, hb⟩ := hex
    exact ⟨a, b, hba.symm, ha, hb⟩
  · push Not at hex
    have hea : f.eigenspace a = ⊤ := by
      rw [← hf.iSup_eigenspace_eq_top]
      apply le_antisymm (le_iSup (fun b : F => f.eigenspace b) a)
      refine iSup_le fun b => ?_
      by_cases hba : b = a
      · subst b
        exact le_rfl
      · have hb : ¬f.HasEigenvalue b := hex b hba
        have : f.eigenspace b = ⊥ :=
          not_ne_iff.mp (Module.End.hasEigenvalue_iff.not.mp hb)
        simp [this]
    exfalso
    apply hnonscalar a
    rw [← sub_eq_zero]
    have hker : (f - a • 1).ker = ⊤ := by
      simpa only [Module.End.eigenspace_def] using hea
    exact LinearMap.ker_eq_top.mp hker

/-- On a vector space of dimension `2`, every eigenspace of an endomorphism that is not a
scalar multiple of the identity has dimension `1`. -/
lemma finrank_eigenspace_eq_one
    {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (f : Module.End F V) (hdim : Module.finrank F V = 2)
    (hnonscalar : ∀ a : F, f ≠ a • 1) {a : F} (ha : f.HasEigenvalue a) :
    Module.finrank F (f.eigenspace a) = 1 := by
  have hge : 1 ≤ Module.finrank F (f.eigenspace a) :=
    Submodule.one_le_finrank_iff.mpr (Module.End.hasEigenvalue_iff.mp ha)
  have hle : Module.finrank F (f.eigenspace a) ≤ 2 :=
    hdim ▸ Submodule.finrank_le (f.eigenspace a)
  have hne : Module.finrank F (f.eigenspace a) ≠ 2 := by
    intro heq
    have htop : f.eigenspace a = ⊤ :=
      Submodule.eq_top_of_finrank_eq (heq.trans hdim.symm)
    apply hnonscalar a
    rw [← sub_eq_zero]
    have hker : (f - a • 1).ker = ⊤ := by
      simpa only [Module.End.eigenspace_def] using htop
    exact LinearMap.ker_eq_top.mp hker
  omega

/-- If the linear map of `A : GL (Fin 2) F` is a scalar multiple `a • 1` of the identity,
then the class of `A` in `PGL₂(F)` is trivial. -/
lemma mk_eq_one_of_toLin_eq_smul {F : Type*} [Field F]
    (A : GL (Fin 2) F) (a : F)
    (h : (↑(Matrix.GeneralLinearGroup.toLin A) : Module.End F (Fin 2 → F)) = a • 1) :
    Matrix.ProjGenLinGroup.mk A = 1 := by
  have hmatrix : (A : Matrix (Fin 2) (Fin 2) F) = Matrix.scalar (Fin 2) a := by
    ext i j
    have hv := LinearMap.congr_fun h (Pi.single j 1)
    by_cases hij : i = j
    · subst j
      simpa [Matrix.GeneralLinearGroup.toLin_apply] using congrFun hv i
    · simpa [Matrix.GeneralLinearGroup.toLin_apply, hij] using congrFun hv i
  have ha : a ≠ 0 := by
    intro ha
    apply A.det_ne_zero
    rw [hmatrix, ha]
    simp
  rw [Matrix.ProjGenLinGroup.mk_eq_one,
    Matrix.GeneralLinearGroup.center_eq_range_scalar]
  exact ⟨Units.mk0 a ha, by ext i j; simp [hmatrix]⟩

/-- The chosen representative of a point of the projective line `ℙ(F²)` fixed by the class
of `A : GL (Fin 2) F` in `PGL₂(F)` is an eigenvector of the linear map of `A`. -/
lemma fixed_hasEigenvector {F : Type*} [Field F]
    (A : GL (Fin 2) F)
    (x : MulAction.fixedBy (Projectivization F (Fin 2 → F))
      (Matrix.ProjGenLinGroup.mk A)) :
    ∃ a : F, Module.End.HasEigenvector
      (↑(Matrix.GeneralLinearGroup.toLin A) : Module.End F (Fin 2 → F)) a x.1.rep := by
  have hp := MulAction.mem_fixedBy.mp x.2
  rw [← Projectivization.mk_rep x.1] at hp
  rw [Projectivization.PGL.mk_smul_mk] at hp
  obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff F _ _ _ _).mp hp
  refine ⟨a, Module.End.hasEigenvector_iff.mpr ⟨?_, x.1.rep_ne_zero⟩⟩
  rw [Module.End.mem_eigenspace_iff]
  simpa [Matrix.GeneralLinearGroup.toLin_apply, Units.smul_def,
    Matrix.smul_eq_mulVec] using ha.symm

end

end MetaMathlibExt.PGL2FixedPoints
