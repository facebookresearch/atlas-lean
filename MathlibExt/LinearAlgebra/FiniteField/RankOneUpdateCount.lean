/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.Module.LinearMap.DivisionRing
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import MathlibExt.LinearAlgebra.Matrix.RankAddGeneral

/-!
# Rank changes under rank-one updates over a finite field

Count nonzero outer products first. A rank increase needs both a direction outside the image
and a functional not vanishing on the kernel. For a decrease the direction belongs to the
image, and a functional on that image must take the value `-1` there. Each rank-one map has
exactly one presentation per nonzero vector in its image line.
-/

namespace Matrix.RankOneCount

open Module

open Module Submodule

/-- Choosing a nonzero vector on the image line determines the scalar functional. -/
private theorem count_outer (K V W : Type*) [Field K] [Finite K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W] (P : (V →ₗ[K] W) → Prop) :
    Nat.card {e : V →ₗ[K] W // finrank K e.range = 1 ∧ P e} * (Nat.card K - 1) =
      Nat.card {z : W × Dual K V // z.1 ≠ 0 ∧ z.2 ≠ 0 ∧ P (z.2.smulRight z.1)} := by
  classical
  let Maps := {e : V →ₗ[K] W // finrank K e.range = 1 ∧ P e}
  let Pairs := {z : W × Dual K V // z.1 ≠ 0 ∧ z.2 ≠ 0 ∧ P (z.2.smulRight z.1)}
  let Vectors (e : Maps) := {w : e.1.range // w ≠ 0}
  let mark : Pairs → (e : Maps) × Vectors e := fun ⟨⟨w, f⟩, hw, hf, hP⟩ ↦ by
    have hr := LinearMap.range_smulRight_apply hf w
    exact ⟨⟨f.smulRight w, by rw [hr, finrank_span_singleton hw], hP⟩,
      ⟨⟨w, hr ▸ mem_span_singleton_self w⟩, fun h ↦ hw (congrArg Subtype.val h)⟩⟩
  have bij : Function.Bijective mark := by
    constructor
    · rintro ⟨⟨w, f⟩, hw, hf, hP⟩ ⟨⟨u, g⟩, hu, hg, hQ⟩ h
      obtain rfl : w = u := congrArg (fun s => (s.2.1 : W)) h
      have he : f.smulRight w = g.smulRight w := congrArg (fun s => s.1.1) h
      have : f = g := LinearMap.ext fun x ↦ smul_left_injective K hw (DFunLike.congr_fun he x)
      subst g
      rfl
    · rintro ⟨⟨e, he, hP⟩, ⟨⟨w, hw⟩, hw0⟩⟩
      have hn : w ≠ 0 := fun h ↦ hw0 (Subtype.ext h)
      suffices ∃ f : Dual K V, f ≠ 0 ∧ f.smulRight w = e by
        obtain ⟨f, hf, rfl⟩ := this
        exact ⟨⟨(w, f), hn, hf, hP⟩, rfl⟩
      have hr := eq_span_singleton_of_mem_of_finrank_eq_one he hw hn
      let r := e.codRestrict (K ∙ w) fun x ↦ hr ▸ LinearMap.mem_range_self e x
      let f := (LinearEquiv.coord K W w hn).toLinearMap.comp r
      have hfe : f.smulRight w = e := LinearMap.ext fun x ↦
        LinearEquiv.coord_apply_smul K W w hn (r x)
      refine ⟨f, ?_, hfe⟩
      intro h
      obtain ⟨x, hx⟩ := hw
      exact hn (by simpa [← hfe, h] using hx.symm)
  have : Finite (V →ₗ[K] W) := Module.finite_of_finite K
  let : Fintype Maps := Fintype.ofFinite _
  have : Finite W := Module.finite_of_finite K
  have hcard (e : Maps) : Nat.card (Vectors e) = Nat.card K - 1 := by
    let : Fintype e.1.range := Fintype.ofFinite _
    change Nat.card {w : e.1.range // w ≠ 0} = _
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl (· = 0), Fintype.card_subtype_eq,
      Fintype.card_eq_nat_card, Module.natCard_eq_pow_finrank (K := K), e.2.1, pow_one]
  change Nat.card Maps * (Nat.card K - 1) = Nat.card Pairs
  rw [Nat.card_eq_of_bijective mark bij, Nat.card_sigma]
  simp [hcard]

open Module

section

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

private theorem outside_ker (A : V →ₗ[K] W) (x : W) (φ : Dual K V) (hx : x ∉ A.range) :
    (A + φ.smulRight x).ker = A.ker ⊓ φ.ker := by
  ext v
  change A v + φ v • x = 0 ↔ A v = 0 ∧ φ v = 0
  constructor
  · intro hv
    have hφ : φ v = 0 := by
      by_contra hn
      apply hx
      apply (A.range.smul_mem_iff hn).mp
      rw [eq_neg_of_add_eq_zero_right hv]
      exact A.range.neg_mem (A.mem_range_self v)
    exact ⟨by simpa [hφ] using hv, hφ⟩
  · rintro ⟨hA, hφ⟩
    simp [hA, hφ]

variable [FiniteDimensional K V]

/-- An update in a direction outside the image cannot lower the rank. -/
private theorem outside_rank_ge (A : V →ₗ[K] W) (x : W) (φ : Dual K V) (hx : x ∉ A.range) :
    finrank K A.range ≤ finrank K (A + φ.smulRight x).range := by
  have h : (A + φ.smulRight x).ker ≤ A.ker := by rw [outside_ker A x φ hx]; exact inf_le_left
  have := Submodule.finrank_mono h
  have := A.finrank_range_add_finrank_ker
  have := (A + φ.smulRight x).finrank_range_add_finrank_ker
  omega

private theorem up_iff (A : V →ₗ[K] W) (x : W) (φ : Dual K V) :
    finrank K (A + φ.smulRight x).range = finrank K A.range + 1 ↔
      x ∉ A.range ∧ φ ∉ A.ker.dualAnnihilator := by
  have h₁ := A.finrank_range_add_finrank_ker
  have h₂ := (A + φ.smulRight x).finrank_range_add_finrank_ker
  by_cases hx : x ∈ A.range
  · have h : (A + φ.smulRight x).range ≤ A.range := by
      rintro _ ⟨v, rfl⟩
      exact A.range.add_mem (A.mem_range_self v) (A.range.smul_mem _ hx)
    have := Submodule.finrank_mono h
    simp only [hx, not_true_eq_false, false_and, iff_false]
    omega
  · rw [outside_ker A x φ hx] at h₂
    have hvan : φ ∈ A.ker.dualAnnihilator ↔ A.ker ≤ φ.ker :=
      Submodule.mem_dualAnnihilator φ
    by_cases hφ : A.ker ≤ φ.ker
    · rw [inf_eq_left.mpr hφ] at h₂
      simp only [hvan, hφ, not_true_eq_false, and_false, iff_false]
      omega
    · have hlt : A.ker ⊓ φ.ker < A.ker := lt_of_le_of_ne inf_le_left fun he ↦
        hφ (inf_eq_left.mp he)
      have := Submodule.finrank_lt_finrank_of_lt hlt
      have hle : (A + φ.smulRight x).range ≤ A.range ⊔ Submodule.span K {x} := by
        rintro _ ⟨v, rfl⟩
        exact Submodule.add_mem_sup (A.mem_range_self v)
          ((Submodule.span K {x}).smul_mem _ (Submodule.mem_span_singleton_self x))
      have hbound := (Submodule.finrank_mono hle).trans
        (Submodule.finrank_add_le_finrank_add_finrank _ _)
      have hx₀ : x ≠ 0 := fun he ↦ hx (he ▸ A.range.zero_mem)
      rw [finrank_span_singleton hx₀] at hbound
      simp only [hx, hvan, hφ, not_false_eq_true, and_self, iff_true]
      omega

end

private theorem card_outside (K E : Type*) [Field K] [Finite K] [AddCommGroup E] [Module K E]
    [FiniteDimensional K E] (S : Submodule K E) :
    Nat.card {v : E // v ∉ S} = Nat.card K ^ finrank K E - Nat.card K ^ finrank K S := by
  classical
  have : Finite E := Module.finite_of_finite K
  let := Fintype.ofFinite E
  calc
    Nat.card {v : E // v ∉ S} = Nat.card E - Nat.card S := by
      simpa only [Nat.card_eq_fintype_card] using Fintype.card_subtype_compl (fun v : E ↦ v ∈ S)
    _ = _ := by rw [Module.natCard_eq_pow_finrank (K := K) (V := E),
      Module.natCard_eq_pow_finrank (K := K) (V := S)]

private theorem up_reps (K V W : Type*) [Field K] [Finite K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (A : V →ₗ[K] W) :
    Nat.card {z : W × Module.Dual K V // z.1 ≠ 0 ∧ z.2 ≠ 0 ∧
      Module.finrank K (A + z.2.smulRight z.1).range = Module.finrank K A.range + 1} =
      (Nat.card K ^ Module.finrank K W - Nat.card K ^ Module.finrank K A.range) *
      (Nat.card K ^ Module.finrank K V - Nat.card K ^ Module.finrank K A.range) := by
  let e : {z : W × Dual K V // z.1 ≠ 0 ∧ z.2 ≠ 0 ∧
      finrank K (A + z.2.smulRight z.1).range = finrank K A.range + 1} ≃
      {x : W // x ∉ A.range} × {φ : Dual K V // φ ∉ A.ker.dualAnnihilator} :=
    { toFun := fun ⟨⟨x, φ⟩, _, _, h⟩ ↦
        let hp := (up_iff A x φ).mp h
        (⟨x, hp.1⟩, ⟨φ, hp.2⟩)
      invFun := fun ⟨⟨x, hx⟩, ⟨φ, hφ⟩⟩ ↦
        ⟨(x, φ), fun (he : x = 0) ↦ hx (he ▸ A.range.zero_mem),
          fun (he : φ = 0) ↦ hφ (he ▸ A.ker.dualAnnihilator.zero_mem), (up_iff A x φ).mpr ⟨hx, hφ⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hAnn : finrank K A.ker.dualAnnihilator = finrank K A.range := by
    have := Subspace.finrank_add_finrank_dualAnnihilator_eq A.ker
    have := A.finrank_range_add_finrank_ker
    omega
  rw [Nat.card_congr e, Nat.card_prod, card_outside K W, card_outside K (Dual K V),
    Subspace.dual_finrank_eq, hAnn]

open Module

private theorem down_iff {K V W : Type*} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W]
    (A : V →ₗ[K] W) (x : W) (f : Module.Dual K V) :
    finrank K (A + f.smulRight x).range + 1 = finrank K A.range ↔
      ∃ (u : A.range) (g : Module.Dual K A.range),
        (u : W) = x ∧ f = g.comp A.rangeRestrict ∧ g u = -1 := by
  classical
  constructor
  · let B := A + f.smulRight x
    intro hdrop
    change finrank K B.range + 1 = finrank K A.range at hdrop
    have hin : x ∈ A.range := by
      by_contra hout
      have hle : finrank K A.range ≤ finrank K B.range := outside_rank_ge A x f hout
      omega
    have hout : x ∉ B.range := by
      intro hxB
      have hle : A.range ≤ B.range := by
        rintro _ ⟨v, rfl⟩
        have hB := B.range.sub_mem (B.mem_range_self v) (B.range.smul_mem (f v) hxB)
        change A v + f v • x - f v • x ∈ B.range at hB
        simpa using hB
      have := Submodule.finrank_mono hle
      omega
    -- Separate x from the updated image by a functional on the quotient.
    have hq : B.range.mkQ x ≠ 0 := fun h ↦ hout ((Submodule.Quotient.mk_eq_zero _).mp h)
    obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one K hq
    refine ⟨⟨x, hin⟩, -(φ.comp (B.range.mkQ.comp A.range.subtype)), rfl, ?_, ?_⟩
    · ext v
      change f v = -φ (B.range.mkQ (A v))
      have hv : B.range.mkQ (A v + f v • x) = 0 :=
        (Submodule.Quotient.mk_eq_zero _).mpr (B.mem_range_self v)
      rw [eq_neg_iff_add_eq_zero, add_comm]
      simpa only [map_add, map_smul, hφ, smul_eq_mul, mul_one, map_zero] using congrArg φ hv
    · change -φ (B.range.mkQ x) = -1
      rw [hφ]
  · rintro ⟨u, g, rfl, rfl, hgu⟩
    -- The updated image is precisely the hyperplane ker g inside the old image.
    have hr : (A + (g.comp A.rangeRestrict).smulRight (u : W)).range =
        g.ker.map A.range.subtype := by
      apply le_antisymm
      · rintro _ ⟨v, rfl⟩
        refine ⟨A.rangeRestrict v + g (A.rangeRestrict v) • u, ?_, rfl⟩
        simp [LinearMap.mem_ker, hgu]
      · rintro _ ⟨z, hz, rfl⟩
        obtain ⟨v, hv⟩ := A.surjective_rangeRestrict z
        refine ⟨v, ?_⟩
        change (A.rangeRestrict v : W) + g (A.rangeRestrict v) • (u : W) = (z : W)
        simp [hv, LinearMap.mem_ker.mp hz]
    have hg : g ≠ 0 := by
      rintro rfl
      simp at hgu
    rw [hr, ← (Submodule.equivMapOfInjective _ A.range.injective_subtype g.ker).finrank_eq]
    exact Module.Dual.finrank_ker_add_one_of_ne_zero hg

section Evaluation

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

private abbrev Presentations (A : V →ₗ[K] W) :=
  {z : W × Module.Dual K V // z.1 ≠ 0 ∧ z.2 ≠ 0 ∧
    ∃ (u : A.range) (g : Module.Dual K A.range),
      (u : W) = z.1 ∧ z.2 = g.comp A.rangeRestrict ∧ g u = -1}

/-- A range vector and a functional in its evaluation fiber give a unique presentation. -/
private noncomputable def fiberEquivPresentations (A : V →ₗ[K] W) :
    (Σ u : {u : A.range // u ≠ 0}, {g : Module.Dual K A.range // g u.val = -1}) ≃
      Presentations A := by
  have onto := LinearMap.range_eq_top.mp A.range_rangeRestrict
  let present : (Σ u : {u : A.range // u ≠ 0},
      {g : Module.Dual K A.range // g u.val = -1}) → Presentations A := fun p => by
    let u := p.1.val
    let g := p.2.val
    refine ⟨⟨u, g.comp A.rangeRestrict⟩, fun h => p.1.property (Subtype.ext h), ?_,
      u, g, rfl, rfl, p.2.property⟩
    intro h
    obtain ⟨v, hv⟩ := onto u
    have hz : g (A.rangeRestrict v) = 0 := LinearMap.congr_fun h v
    have hg : g u = -1 := p.2.property
    rw [hv, hg] at hz
    simp at hz
  refine Equiv.ofBijective present ⟨?_, ?_⟩
  · rintro ⟨⟨u, hu⟩, ⟨g, hg⟩⟩ ⟨⟨u', hu'⟩, ⟨g', hg'⟩⟩ h
    have huu : u = u' := Subtype.ext (congrArg (fun z : Presentations A => z.val.1) h)
    subst u'
    have hcomp : g.comp A.rangeRestrict = g'.comp A.rangeRestrict :=
      congrArg (fun z : Presentations A => z.val.2) h
    have hgg : g = g' := by
      ext x
      obtain ⟨v, rfl⟩ := onto x
      exact LinearMap.congr_fun hcomp v
    subst g'
    rfl
  · rintro ⟨⟨w, f⟩, hw, _, u, g, huw, hfg, hg⟩
    have hu : u ≠ 0 := by
      rintro rfl
      exact hw huw.symm
    exact ⟨⟨⟨u, hu⟩, ⟨g, hg⟩⟩, Subtype.ext (Prod.ext huw hfg.symm)⟩

/-- Translation by a unit-evaluating functional identifies the `-1` fiber with the kernel. -/
private theorem card_eval_neg_one [FiniteDimensional K V] (u : V) (hu : u ≠ 0) :
    Nat.card {g : Module.Dual K V // g u = -1} = Nat.card K ^ (Module.finrank K V - 1) := by
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one K hu
  let ev := Module.Dual.eval K V u
  have hsurj : Function.Surjective ev := by
    intro c
    exact ⟨c • f, by simp [ev, hf]⟩
  let translate : {g : Module.Dual K V // g u = -1} ≃ ev.ker := {
    toFun := fun g => ⟨g.val + f, by change g.val u + f u = 0; simp [g.property, hf]⟩
    invFun := fun h => ⟨h.val - f, by
      have hh : h.val u = 0 := h.property
      change h.val u - f u = -1
      simp [hh, hf]⟩
    left_inv := fun g => Subtype.ext (add_sub_cancel_right _ _)
    right_inv := fun h => Subtype.ext (sub_add_cancel _ _) }
  have hrank := ev.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self,
    Subspace.dual_finrank_eq] at hrank
  have hker : Module.finrank K ev.ker = Module.finrank K V - 1 := by omega
  rw [Nat.card_congr translate, Module.natCard_eq_pow_finrank (K := K), hker]

/-- Sum the scalar-evaluation fibers over the nonzero range vectors. -/
private theorem card_lowered_presentations [Finite K] [FiniteDimensional K V]
    [FiniteDimensional K W]
    (A : V →ₗ[K] W) :
    Nat.card {z : W × Module.Dual K V // z.1 ≠ 0 ∧ z.2 ≠ 0 ∧
      ∃ (u : A.range) (g : Module.Dual K A.range),
        (u : W) = z.1 ∧ z.2 = g.comp A.rangeRestrict ∧ g u = -1} =
      (Nat.card K ^ Module.finrank K A.range - 1) *
        Nat.card K ^ (Module.finrank K A.range - 1) := by
  classical
  have : Finite A.range := Module.finite_of_finite K
  have : Finite (Module.Dual K A.range) := Module.finite_of_finite K
  let : Fintype A.range := Fintype.ofFinite _
  have hbase : Fintype.card {u : A.range // u ≠ 0} = Nat.card K ^ Module.finrank K A.range - 1 := by
    calc
      _ = Fintype.card A.range - 1 := by
        rw [Fintype.card_subtype_compl (fun u : A.range => u = 0)]
        simp
      _ = _ := by rw [Fintype.card_eq_nat_card, Module.natCard_eq_pow_finrank (K := K)]
  have hfiber (u : {u : A.range // u ≠ 0}) :
      Nat.card {g : Module.Dual K A.range // g u.val = -1} =
        Nat.card K ^ (Module.finrank K A.range - 1) := card_eval_neg_one u.val u.property
  rw [Nat.card_congr (fiberEquivPresentations A).symm, Nat.card_sigma]
  simp [hfiber, hbase]

end Evaluation

private theorem matrix_presentations {K : Type*} [Field K] [Finite K] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) K) (Q : ℕ → Prop) :
    Nat.card {E : Matrix (Fin m) (Fin n) K // E.rank = 1 ∧ Q (A + E).rank} * (Nat.card K - 1) =
      Nat.card {z : (Fin m → K) × Dual K (Fin n → K) // z.1 ≠ 0 ∧ z.2 ≠ 0 ∧
        Q (finrank K (A.toLin' + z.2.smulRight z.1).range)} := by
  let P (f : (Fin n → K) →ₗ[K] (Fin m → K)) := Q (finrank K (A.toLin' + f).range)
  have e : {E : Matrix (Fin m) (Fin n) K // E.rank = 1 ∧ Q (A + E).rank} ≃
      {f : (Fin n → K) →ₗ[K] (Fin m → K) // finrank K f.range = 1 ∧ P f} := by
    apply Matrix.toLin'.toEquiv.subtypeEquiv
    intro E
    change (E.rank = 1 ∧ Q (finrank K (Matrix.toLin' (A + E)).range)) ↔ _
    rw [map_add]
    rfl
  rw [Nat.card_congr e]
  exact count_outer K (Fin n → K) (Fin m → K) P

private theorem nonzero_card (K U : Type*) [Field K] [Finite K] [AddCommGroup U] [Module K U]
    [FiniteDimensional K U] : Nat.card {u : U // u ≠ 0} = Nat.card K ^ finrank K U - 1 := by
  classical
  have : Finite U := Module.finite_of_finite K
  let _ := Fintype.ofFinite U
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl (· = 0), Fintype.card_subtype_eq,
    Fintype.card_eq_nat_card, Module.natCard_eq_pow_finrank (K := K)]

private theorem total_reps {K : Type*} [Field K] [Finite K] (m n : ℕ) :
    Nat.card {z : (Fin m → K) × Dual K (Fin n → K) // z.1 ≠ 0 ∧ z.2 ≠ 0} =
      (Nat.card K ^ m - 1) * (Nat.card K ^ n - 1) := by
  let e : {x : Fin m → K // x ≠ 0} × {f : Dual K (Fin n → K) // f ≠ 0} ≃
      {z : (Fin m → K) × Dual K (Fin n → K) // z.1 ≠ 0 ∧ z.2 ≠ 0} := {
    toFun := fun z => ⟨(z.1.1, z.2.1), z.1.2, z.2.2⟩
    invFun := fun z => (⟨z.1.1, z.2.1⟩, ⟨z.1.2, z.2.2⟩)
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  rw [← Nat.card_congr e, Nat.card_prod]
  rw [nonzero_card K (Fin m → K), nonzero_card K (Dual K (Fin n → K)),
    Subspace.dual_finrank_eq, Module.finrank_fin_fun,
    Module.finrank_fin_fun]

-- A rank-one change moves the rank by at most one in either direction.
private theorem partition_updates {K : Type*} [Field K] [Finite K] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) K) :
    Nat.card {E : Matrix (Fin m) (Fin n) K // E.rank = 1} =
      Nat.card {E : Matrix (Fin m) (Fin n) K // E.rank = 1 ∧ (A + E).rank = A.rank + 1} +
      Nat.card {E : Matrix (Fin m) (Fin n) K // E.rank = 1 ∧ (A + E).rank + 1 = A.rank} +
      Nat.card {E : Matrix (Fin m) (Fin n) K // E.rank = 1 ∧ (A + E).rank = A.rank} := by
  classical
  let M := Matrix (Fin m) (Fin n) K
  let up (E : M) := E.rank = 1 ∧ (A + E).rank = A.rank + 1
  let dn (E : M) := E.rank = 1 ∧ (A + E).rank + 1 = A.rank
  let eq (E : M) := E.rank = 1 ∧ (A + E).rank = A.rank
  let e : {E : M // E.rank = 1} ≃ ({E // up E} ⊕ {E // dn E}) ⊕ {E // eq E} := {
    toFun := fun a => if hu : (A + a.val).rank = A.rank + 1 then .inl (.inl ⟨_, a.2, hu⟩)
      else if hd : (A + a.val).rank + 1 = A.rank then .inl (.inr ⟨_, a.2, hd⟩)
      else .inr ⟨a.val, a.2, by
        have hb := rank_add_le A a.val
        have ha := rank_sub_le (A + a.val) a.val
        rw [add_sub_cancel_right] at ha
        rw [a.property] at hb ha
        omega⟩
    invFun := Sum.elim (Sum.elim (fun u => ⟨u.1,u.2.1⟩) (fun d => ⟨d.1,d.2.1⟩))
      (fun a => ⟨a.1,a.2.1⟩)
    left_inv := by intro a; dsimp only; split_ifs <;> rfl
    right_inv := by
      rintro ((⟨a, ha, hu⟩ | ⟨a, ha, hd⟩) | ⟨a, ha, he⟩)
      · dsimp; simp [hu]
      · dsimp; simp [show (A + a).rank ≠ A.rank + 1 by omega, hd]
      · dsimp; simp [he] }
  rw [Nat.card_congr e, Nat.card_sum, Nat.card_sum]

end Matrix.RankOneCount

namespace Matrix

open Module RankOneCount

/-- **Rank distribution of rank-one updates over a finite field.** Fix an $m\times n$ matrix $A$
of rank $r$ over a finite field with $q$ elements. Among matrices $E$ of rank exactly one, let
$U,D,S$ count those for which adding $E$ raises the rank by one, lowers it by one, or leaves it
unchanged, respectively. These cases exhaust all rank-one updates. Their counts are

$$U=\frac{(q^m-q^r)(q^n-q^r)}{q-1},\qquad D=\frac{(q^r-1)q^{r-1}}{q-1},$$

with $D=0$ when $r=0$, and $S=(q^m-1)(q^n-1)/(q-1)-U-D$. For an empty row or column index
the three counts are zero. Distinct update matrices are counted, not their factorizations.

Source: A. L. Gavrilyuk and J. H. Koolen, *A characterization of the graphs of bilinear
$(d\times d)$-forms over $\mathbb F_2$*, Combinatorica 39 (2018), 289–321,
[DOI](https://doi.org/10.1007/s00493-017-3573-4), read in
[arXiv:1511.09435v2](https://arxiv.org/pdf/1511.09435v2), §1, p. 2, and §2.4, (5)–(6),
p. 9 and Result 2.2, p. 10. For rectangular bilinear forms graphs over a finite field, with
both dimensions at least two, they give the classical parameters and attribute them to Brouwer,
Cohen and Neumaier, their reference [4], Table 6.1 (not read). The explicit update counts in
all matrix sizes, including the boundary ranks and empty dimensions, are derived here. -/
public theorem natCard_rank_one_updates {K : Type*} [Field K] [Finite K] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) K) :
    let q := Nat.card K
    let r := A.rank
    let up := (q ^ m - q ^ r) * (q ^ n - q ^ r) / (q - 1)
    let down := (q ^ r - 1) * q ^ (r - 1) / (q - 1)
    let all := (q ^ m - 1) * (q ^ n - 1) / (q - 1)
    Nat.card {E : Matrix (Fin m) (Fin n) K // E.rank = 1 ∧ (A + E).rank = r + 1} = up ∧
      Nat.card {E : Matrix (Fin m) (Fin n) K // E.rank = 1 ∧ (A + E).rank + 1 = r} = down ∧
      Nat.card {E : Matrix (Fin m) (Fin n) K // E.rank = 1 ∧ (A + E).rank = r} =
        all - up - down := by
  let q := Nat.card K
  let r := A.rank
  let V := Fin n → K
  let W := Fin m → K
  let f := A.toLin'
  have hq : 0 < q - 1 := Nat.sub_pos_of_lt Finite.one_lt_card
  have divide {x y : ℕ} (h : x * (q - 1) = y) : x = y / (q - 1) := by
    rw [← h, Nat.mul_div_cancel _ hq]
  have hu := matrix_presentations A (· = r + 1)
  have hrepu := up_reps K V W f
  change Nat.card _ = (q ^ finrank K W - q ^ r) * (q ^ finrank K V - q ^ r) at hrepu
  rw [show finrank K W = m from finrank_fin_fun K, show finrank K V = n from finrank_fin_fun K]
    at hrepu
  have up := divide (hu.trans hrepu)
  have hd := matrix_presentations A (fun k => k + 1 = r)
  have hrepd := card_lowered_presentations f
  have eqv := Equiv.subtypeEquivRight (fun z : W × Dual K V =>
    and_congr_right (a := z.1 ≠ 0) (fun _ =>
      and_congr_right (a := z.2 ≠ 0) fun _ => down_iff f z.1 z.2))
  have down := divide (hd.trans ((Nat.card_congr eqv).trans hrepd))
  have ht := matrix_presentations A (fun _ => True)
  simp only [and_true] at ht
  have total := divide (ht.trans (total_reps (K := K) m n))
  refine ⟨up, down, ?_⟩
  have split := partition_updates A
  have subtract {t u d s : ℕ} (h : t = u + d + s) : s = t - u - d := by omega
  rw [up, down, total] at split
  exact subtract split

end Matrix
