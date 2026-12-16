/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.PoincareDuality.Defs
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Contraction
public import Mathlib.LinearAlgebra.DFinsupp
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.DirectSum.TensorProduct
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Tensor products of Poincaré duality algebras and transport along isomorphisms

For commutative `ℝ`-algebras `R₁`, `R₂` graded by subspaces `A₁ p`, `A₂ q` and linear functionals
`deg₁`, `deg₂`, the tensor product `R₁ ⊗[ℝ] R₂` is graded by
`tensorGrading A₁ A₂ k = ⨆_{p + q = k} A₁ p ⊗ A₂ q` and carries the functional
`tensorDeg deg₁ deg₂ (a ⊗ b) = deg₁ a * deg₂ b`. Following the discussion before Proposition 7.7
of K. Adiprasito, J. Huh and E. Katz, *Hodge theory for combinatorial geometries*,
Ann. of Math. 188 (2018), the tensor product of Poincaré duality algebras of dimensions `r₁` and
`r₂` is a Poincaré duality algebra of dimension `r₁ + r₂`
(`IsPoincareDualityAlgebra.tensorProduct`).

## Main results

* `IsPoincareDualityAlgebra.of_algEquiv_smul`, `hardLefschetz_iff_of_algEquiv`,
  `hodgeRiemann_iff_of_algEquiv_smul`: Poincaré duality, the hard Lefschetz property and the
  Hodge–Riemann relations are invariant under algebra isomorphisms preserving the gradings and
  rescaling the degree by a positive constant.
* `IsPoincareDualityAlgebra.tensorProduct`: the tensor product of Poincaré duality algebras is a
  Poincaré duality algebra.
* `finrank_tensorGrading`: `dim (A₁ ⊗ A₂)ₖ = ∑_{p + q = k} dim A₁ p * dim A₂ q`.
* `map_assoc_tensorGrading`, `tensorDeg_assoc`, `map_comm_tensorGrading`, `tensorDeg_comm`,
  `map_rid_tensorGrading`, `tensorDeg_rid`, `map_lid_tensorGrading`, `tensorDeg_lid`: the
  associativity, commutativity and unit isomorphisms of tensor products respect the tensor
  product gradings and degrees; `ℝ` graded by `unitGrading` is a Poincaré duality algebra of
  dimension `0` (`isPoincareDualityAlgebra_unitGrading`).
-/

@[expose] public section

namespace MathlibExt.RingTheory.PoincareDuality

open TensorProduct Finset.HasAntidiagonal

section Transport

variable {R R' : Type*} [CommRing R] [Algebra ℝ R] [CommRing R'] [Algebra ℝ R']
  {A : ℕ → Submodule ℝ R} {A' : ℕ → Submodule ℝ R'} {deg : R →ₗ[ℝ] ℝ} {deg' : R' →ₗ[ℝ] ℝ}
  {r : ℕ}

private theorem mem_iff_symm_mem (e : R ≃ₐ[ℝ] R') (hA : ∀ q, (A q).map e.toLinearMap = A' q)
    {q : ℕ} {x : R'} : x ∈ A' q ↔ e.symm x ∈ A q := by
  rw [← hA q, ← AlgEquiv.toLinearEquiv_toLinearMap, Submodule.mem_map_equiv]
  rfl

private theorem apply_mem_iff (e : R ≃ₐ[ℝ] R') (hA : ∀ q, (A q).map e.toLinearMap = A' q)
    {q : ℕ} {x : R} : e x ∈ A' q ↔ x ∈ A q := by
  rw [mem_iff_symm_mem e hA, AlgEquiv.symm_apply_apply]

private theorem map_symm_eq (e : R ≃ₐ[ℝ] R') (hA : ∀ q, (A q).map e.toLinearMap = A' q)
    (q : ℕ) : (A' q).map e.symm.toLinearMap = A q := by
  ext x
  rw [← AlgEquiv.toLinearEquiv_toLinearMap, Submodule.mem_map_equiv]
  exact apply_mem_iff e hA

/-- Transport of a Poincaré duality algebra structure along an algebra isomorphism `e` that maps
each `A q` onto `A' q` and rescales the degree by a nonzero constant: `deg' (e x) = c * deg x`. -/
theorem IsPoincareDualityAlgebra.of_algEquiv_smul (h : IsPoincareDualityAlgebra A r deg)
    (e : R ≃ₐ[ℝ] R') (hA : ∀ q, (A q).map e.toLinearMap = A' q) {c : ℝ} (hc : c ≠ 0)
    (hdeg : ∀ x, deg' (e x) = c * deg x) : IsPoincareDualityAlgebra A' r deg' where
  isInternal := by
    have hi := (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top A).1 h.isInternal
    rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
    have hA' : A' = Submodule.orderIsoMapComap e.toLinearEquiv ∘ A := funext fun q => by
      rw [Function.comp_apply, Submodule.orderIsoMapComap_apply,
        AlgEquiv.toLinearEquiv_toLinearMap, hA]
    refine ⟨hA' ▸ hi.1.map_orderIso _, ?_⟩
    have : ⨆ q, A' q = (⨆ q, A q).map e.toLinearMap := by
      rw [Submodule.map_iSup]
      simp_rw [hA]
    rw [this, hi.2, Submodule.map_top]
    exact LinearMap.range_eq_top.2 e.surjective
  one_mem := by
    rw [← map_one e, apply_mem_iff e hA]
    exact h.one_mem
  mul_mem := by
    intro p q a b ha hb
    rw [mem_iff_symm_mem e hA] at ha hb ⊢
    rw [map_mul]
    exact h.mul_mem ha hb
  finiteDimensional := by
    intro q
    have := h.finiteDimensional q
    rw [← hA q]
    exact LinearEquiv.finiteDimensional (Submodule.equivMapOfInjective _ e.injective (A q))
  eq_bot_of_lt := by
    intro q hq
    rw [← hA q, h.eq_bot_of_lt q hq, Submodule.map_bot]
  deg_eq_zero := by
    intro q hq a ha
    rw [mem_iff_symm_mem e hA] at ha
    rw [← e.apply_symm_apply a, hdeg, h.deg_eq_zero q hq _ ha, mul_zero]
  eq_zero_of_deg_mul := by
    intro q hq a ha hb
    rw [mem_iff_symm_mem e hA] at ha
    rw [← e.apply_symm_apply a, h.eq_zero_of_deg_mul q hq _ ha fun b hb' => ?_, map_zero]
    have := hb (e b) ((apply_mem_iff e hA).2 hb')
    rwa [← e.apply_symm_apply a, ← map_mul, hdeg, mul_eq_zero, or_iff_right hc] at this

/-- Transport of a Poincaré duality algebra structure along an algebra isomorphism `e` that maps
each `A q` onto `A' q` and satisfies `deg' (e x) = deg x`. -/
theorem IsPoincareDualityAlgebra.of_algEquiv (h : IsPoincareDualityAlgebra A r deg)
    (e : R ≃ₐ[ℝ] R') (hA : ∀ q, (A q).map e.toLinearMap = A' q)
    (hdeg : ∀ x, deg' (e x) = deg x) : IsPoincareDualityAlgebra A' r deg' :=
  h.of_algEquiv_smul e hA one_ne_zero fun x => by rw [hdeg, one_mul]

private theorem HardLefschetz.of_algEquiv {ℓ : R} (h : HardLefschetz A r ℓ) (e : R ≃ₐ[ℝ] R')
    (hA : ∀ q, (A q).map e.toLinearMap = A' q) : HardLefschetz A' r (e ℓ) := by
  intro q hq b hb
  rw [mem_iff_symm_mem e hA] at hb
  obtain ⟨a, ⟨ha, hab⟩, huniq⟩ := h q hq _ hb
  refine ⟨e a, ⟨(apply_mem_iff e hA).2 ha, ?_⟩, fun a' ⟨ha', hab'⟩ => ?_⟩
  · rw [← map_pow, ← map_mul, hab, e.apply_symm_apply]
  · rw [mem_iff_symm_mem e hA] at ha'
    rw [← huniq (e.symm a') ⟨ha', ?_⟩, e.apply_symm_apply]
    rw [← e.symm_apply_apply ℓ, ← map_pow, ← map_mul, hab']

/-- The hard Lefschetz property is invariant under an algebra isomorphism `e` mapping each `A q`
onto `A' q`: `HL(ℓ)` holds for `A` if and only if `HL(e ℓ)` holds for `A'`. -/
theorem hardLefschetz_iff_of_algEquiv (e : R ≃ₐ[ℝ] R') (hA : ∀ q, (A q).map e.toLinearMap = A' q)
    (ℓ : R) : HardLefschetz A r ℓ ↔ HardLefschetz A' r (e ℓ) := by
  refine ⟨fun h => h.of_algEquiv e hA, fun h => ?_⟩
  have := h.of_algEquiv e.symm (map_symm_eq e hA)
  rwa [e.symm_apply_apply] at this

private theorem HodgeRiemann.of_algEquiv_smul {ℓ : R} (h : HodgeRiemann A r deg ℓ)
    (e : R ≃ₐ[ℝ] R') (hA : ∀ q, (A q).map e.toLinearMap = A' q) {c : ℝ} (hc : 0 < c)
    (hdeg : ∀ x, deg' (e x) = c * deg x) : HodgeRiemann A' r deg' (e ℓ) := by
  intro q hq a ha ha0 hprim
  rw [mem_iff_symm_mem e hA] at ha
  have ha0' : e.symm a ≠ 0 := by
    rwa [ne_eq, map_eq_zero_iff _ e.symm.injective]
  have hprim' : ℓ * (ℓ ^ (r - 2 * q) * e.symm a) = 0 := by
    have := congrArg e.symm hprim
    rwa [map_zero, map_mul, map_mul, map_pow, e.symm_apply_apply] at this
  have hpos := h q hq _ ha ha0' hprim'
  rw [← e.apply_symm_apply a, ← map_pow, ← map_mul, ← map_mul, hdeg, mul_left_comm]
  exact mul_pos hc hpos

/-- The Hodge–Riemann relations are invariant under an algebra isomorphism `e` mapping each
`A q` onto `A' q` and rescaling the degree by a positive constant: if `deg' (e x) = c * deg x`
with `0 < c`, then `HR(ℓ)` holds for `(A, deg)` if and only if `HR(e ℓ)` holds for `(A', deg')`. -/
theorem hodgeRiemann_iff_of_algEquiv_smul (e : R ≃ₐ[ℝ] R')
    (hA : ∀ q, (A q).map e.toLinearMap = A' q) {c : ℝ} (hc : 0 < c)
    (hdeg : ∀ x, deg' (e x) = c * deg x) (ℓ : R) :
    HodgeRiemann A r deg ℓ ↔ HodgeRiemann A' r deg' (e ℓ) := by
  refine ⟨fun h => h.of_algEquiv_smul e hA hc hdeg, fun h => ?_⟩
  have := h.of_algEquiv_smul e.symm (map_symm_eq e hA) (inv_pos.2 hc) fun x => by
    rw [← e.apply_symm_apply x, hdeg, e.symm_apply_apply, inv_mul_cancel_left₀ hc.ne']
  rwa [e.symm_apply_apply] at this

/-- The Hodge–Riemann relations are invariant under an algebra isomorphism `e` mapping each
`A q` onto `A' q` with `deg' (e x) = deg x`: `HR(ℓ)` holds for `(A, deg)` if and only if
`HR(e ℓ)` holds for `(A', deg')`. -/
theorem hodgeRiemann_iff_of_algEquiv (e : R ≃ₐ[ℝ] R')
    (hA : ∀ q, (A q).map e.toLinearMap = A' q) (hdeg : ∀ x, deg' (e x) = deg x) (ℓ : R) :
    HodgeRiemann A r deg ℓ ↔ HodgeRiemann A' r deg' (e ℓ) :=
  hodgeRiemann_iff_of_algEquiv_smul e hA one_pos (fun x => by rw [hdeg, one_mul]) ℓ

end Transport

section Tensor

variable {R₁ R₂ : Type*} [CommRing R₁] [Algebra ℝ R₁] [CommRing R₂] [Algebra ℝ R₂]

/-- The grading of `R₁ ⊗[ℝ] R₂` induced by gradings `A₁` of `R₁` and `A₂` of `R₂`: the degree `k`
piece is the span of the images of `A₁ p ⊗ A₂ q → R₁ ⊗ R₂` over all `p + q = k`. -/
def tensorGrading (A₁ : ℕ → Submodule ℝ R₁) (A₂ : ℕ → Submodule ℝ R₂) (k : ℕ) :
    Submodule ℝ (R₁ ⊗[ℝ] R₂) :=
  ⨆ pq ∈ antidiagonal k,
    LinearMap.range (TensorProduct.map (A₁ pq.1).subtype (A₂ pq.2).subtype)

/-- The linear functional on `R₁ ⊗[ℝ] R₂` induced by `deg₁ : R₁ → ℝ` and `deg₂ : R₂ → ℝ`, sending
`a ⊗ b` to `deg₁ a * deg₂ b`. -/
def tensorDeg (deg₁ : R₁ →ₗ[ℝ] ℝ) (deg₂ : R₂ →ₗ[ℝ] ℝ) : R₁ ⊗[ℝ] R₂ →ₗ[ℝ] ℝ :=
  LinearMap.mul' ℝ ℝ ∘ₗ TensorProduct.map deg₁ deg₂

variable {A₁ : ℕ → Submodule ℝ R₁} {A₂ : ℕ → Submodule ℝ R₂}
  {deg₁ : R₁ →ₗ[ℝ] ℝ} {deg₂ : R₂ →ₗ[ℝ] ℝ}

/-- `tensorDeg deg₁ deg₂ (a ⊗ b) = deg₁ a * deg₂ b`. -/
@[simp]
theorem tensorDeg_tmul (a : R₁) (b : R₂) :
    tensorDeg deg₁ deg₂ (a ⊗ₜ[ℝ] b) = deg₁ a * deg₂ b := by
  simp [tensorDeg]

/-- If `a ∈ A₁ p` and `b ∈ A₂ q`, then `a ⊗ b` lies in the degree `p + q` piece of the tensor
product grading. -/
theorem tmul_mem_tensorGrading {p q : ℕ} {a : R₁} {b : R₂} (ha : a ∈ A₁ p) (hb : b ∈ A₂ q) :
    a ⊗ₜ[ℝ] b ∈ tensorGrading A₁ A₂ (p + q) :=
  Submodule.mem_iSup_of_mem (p, q) <| Submodule.mem_iSup_of_mem (by simp)
    ⟨⟨a, ha⟩ ⊗ₜ ⟨b, hb⟩, rfl⟩

/-- The degree `k` piece of the tensor product grading is the span of the pure tensors `a ⊗ b`
with `a ∈ A₁ p`, `b ∈ A₂ q` and `p + q = k`. -/
theorem tensorGrading_eq_span (k : ℕ) :
    tensorGrading A₁ A₂ k = Submodule.span ℝ
      {x | ∃ p q a b, p + q = k ∧ a ∈ A₁ p ∧ b ∈ A₂ q ∧ a ⊗ₜ[ℝ] b = x} := by
  apply le_antisymm
  · refine iSup₂_le fun pq hpq => ?_
    rw [TensorProduct.range_map_eq_span_tmul]
    refine Submodule.span_mono ?_
    rintro _ ⟨a, b, rfl⟩
    exact ⟨pq.1, pq.2, a, b, mem_antidiagonal.1 hpq, a.2, b.2, rfl⟩
  · rw [Submodule.span_le]
    rintro _ ⟨p, q, a, b, rfl, ha, hb, rfl⟩
    exact tmul_mem_tensorGrading ha hb

/-- Induction principle for the degree `k` piece of the tensor product grading: a predicate that
holds for `0`, is closed under addition and scalar multiplication, and holds for every `a ⊗ b`
with `a ∈ A₁ p`, `b ∈ A₂ q`, `p + q = k`, holds on the whole piece. -/
theorem tensorGrading_induction {k : ℕ} {P : R₁ ⊗[ℝ] R₂ → Prop} (zero : P 0)
    (add : ∀ x y, P x → P y → P (x + y)) (smul : ∀ (c : ℝ) x, P x → P (c • x))
    (tmul : ∀ p q a b, p + q = k → a ∈ A₁ p → b ∈ A₂ q → P (a ⊗ₜ[ℝ] b))
    {x : R₁ ⊗[ℝ] R₂} (hx : x ∈ tensorGrading A₁ A₂ k) : P x := by
  rw [tensorGrading_eq_span] at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨p, q, a, b, hpq, ha, hb, rfl⟩ := hx
    exact tmul p q a b hpq ha hb
  | zero => exact zero
  | add x y _ _ hx hy => exact add x y hx hy
  | smul c x _ hx => exact smul c x hx

/-- The degree `k` piece of the tensor product grading lies in a submodule `N` if and only if
`N` contains `a ⊗ b` for all `a ∈ A₁ p` and `b ∈ A₂ q` with `p + q = k`. -/
theorem tensorGrading_le_iff {k : ℕ} {N : Submodule ℝ (R₁ ⊗[ℝ] R₂)} :
    tensorGrading A₁ A₂ k ≤ N ↔
      ∀ p q a b, p + q = k → a ∈ A₁ p → b ∈ A₂ q → a ⊗ₜ[ℝ] b ∈ N := by
  rw [tensorGrading_eq_span, Submodule.span_le]
  constructor
  · intro h p q a b hpq ha hb
    exact h ⟨p, q, a, b, hpq, ha, hb, rfl⟩
  · rintro h _ ⟨p, q, a, b, hpq, ha, hb, rfl⟩
    exact h p q a b hpq ha hb

private theorem tensorGrading_eq_sup (k : ℕ) :
    tensorGrading A₁ A₂ k = (antidiagonal k).sup fun pq =>
      LinearMap.range (TensorProduct.map (A₁ pq.1).subtype (A₂ pq.2).subtype) := by
  rw [Finset.sup_eq_iSup]; rfl

private theorem map_subtype_injective (pq : ℕ × ℕ) :
    Function.Injective (TensorProduct.map (A₁ pq.1).subtype (A₂ pq.2).subtype) :=
  TensorProduct.map_injective_of_flat_flat _ _ (A₁ pq.1).subtype_injective
    (A₂ pq.2).subtype_injective

private theorem isInternal_prod (h₁ : DirectSum.IsInternal A₁) (h₂ : DirectSum.IsInternal A₂) :
    DirectSum.IsInternal fun pq : ℕ × ℕ =>
      LinearMap.range (TensorProduct.map (A₁ pq.1).subtype (A₂ pq.2).subtype) := by
  classical
  let F := fun pq : ℕ × ℕ => TensorProduct.map (A₁ pq.1).subtype (A₂ pq.2).subtype
  let e₁ := LinearEquiv.ofBijective (DirectSum.coeLinearMap A₁) h₁
  let e₂ := LinearEquiv.ofBijective (DirectSum.coeLinearMap A₂) h₂
  let E := (TensorProduct.directSum ℝ ℝ (fun i => A₁ i) (fun j => A₂ j)).symm ≪≫ₗ
    TensorProduct.congr e₁ e₂
  have hE : DirectSum.toModule ℝ (ℕ × ℕ) _ F = E.toLinearMap := by
    refine DirectSum.linearMap_ext ℝ fun ⟨p, q⟩ => TensorProduct.ext' fun a b => ?_
    simp only [E, e₁, e₂, F, LinearMap.coe_comp, Function.comp_apply, DirectSum.toModule_lof,
      map_tmul, Submodule.subtype_apply, LinearEquiv.coe_coe, LinearEquiv.trans_apply,
      directSum_symm_lof_tmul, congr_tmul]
    change (a : R₁) ⊗ₜ[ℝ] (b : R₂) = DirectSum.coeLinearMap A₁ (DirectSum.lof ℝ ℕ _ p a) ⊗ₜ[ℝ]
      DirectSum.coeLinearMap A₂ (DirectSum.lof ℝ ℕ _ q b)
    simp [DirectSum.lof_eq_of, DirectSum.coeLinearMap_of]
  let G := fun pq => LinearEquiv.ofInjective (F pq) (map_subtype_injective pq)
  have hG : DirectSum.coeLinearMap (fun pq => LinearMap.range (F pq)) ∘ₗ
      (DirectSum.congrLinearEquiv G).toLinearMap = DirectSum.toModule ℝ (ℕ × ℕ) _ F := by
    refine DirectSum.linearMap_ext ℝ fun pq => TensorProduct.ext' fun a b => ?_
    simp [G, DirectSum.coe_congrLinearEquiv, F]
  have hbij : Function.Bijective (DirectSum.coeLinearMap fun pq => LinearMap.range (F pq)) := by
    have : DirectSum.coeLinearMap (fun pq => LinearMap.range (F pq)) =
        E.toLinearMap ∘ₗ (DirectSum.congrLinearEquiv G).symm.toLinearMap := by
      rw [← hE, ← hG, LinearMap.comp_assoc, ← LinearEquiv.coe_trans, LinearEquiv.symm_trans_self]
      rfl
    rw [this]
    exact (E.bijective).comp (DirectSum.congrLinearEquiv G).symm.bijective
  exact hbij

private theorem isInternal_tensorGrading (h₁ : DirectSum.IsInternal A₁)
    (h₂ : DirectSum.IsInternal A₂) : DirectSum.IsInternal (tensorGrading A₁ A₂) := by
  classical
  set B := fun pq : ℕ × ℕ =>
    LinearMap.range (TensorProduct.map (A₁ pq.1).subtype (A₂ pq.2).subtype) with hBdef
  have hB := isInternal_prod h₁ h₂
  rw [← hBdef] at hB
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top] at hB ⊢
  refine ⟨fun k => ?_, ?_⟩
  · have h1 : Disjoint (⨆ pq ∈ (antidiagonal k : Set (ℕ × ℕ)), B pq)
        (⨆ pq ∈ {pq : ℕ × ℕ | pq.1 + pq.2 ≠ k}, B pq) :=
      hB.1.disjoint_biSup_biSup'
        (Set.disjoint_left.2 fun pq h h' => h' (mem_antidiagonal.1 h))
        (antidiagonal k).finite_toSet
    refine h1.mono (iSup₂_le fun pq hpq => le_iSup₂_of_le pq (Finset.mem_coe.2 hpq) le_rfl) ?_
    refine iSup₂_le fun j hj => iSup₂_le fun pq hpq => le_iSup₂_of_le pq ?_ le_rfl
    simp only [Set.mem_ofPred_eq, mem_antidiagonal.1 hpq]
    exact hj
  · rw [eq_top_iff, ← hB.2]
    exact iSup_le fun pq =>
      le_iSup_of_le (pq.1 + pq.2) (le_iSup₂_of_le pq (mem_antidiagonal.2 rfl) le_rfl)

private theorem finrank_finset_sup_eq_sum {ι V : Type*} [AddCommGroup V] [Module ℝ V]
    {B : ι → Submodule ℝ V} (hB : iSupIndep B) [∀ i, FiniteDimensional ℝ (B i)]
    (s : Finset ι) : Module.finrank ℝ ↥(s.sup B) = ∑ i ∈ s, Module.finrank ℝ (B i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    have hd : Disjoint (B j) (s.sup B) := by
      have := hB.disjoint_biSup (y := (s : Set ι)) (by simpa using hj)
      rw [Finset.sup_eq_iSup]
      simpa using this
    rw [Finset.sup_insert, Finset.sum_insert hj, ← ih, ← Submodule.finrank_sup_add_finrank_inf_eq,
      hd.eq_bot, finrank_bot, add_zero]

/-- Let $R_1$ and $R_2$ be commutative $\mathbb{R}$-algebras, and let `A₁` and `A₂` be families
of finite-dimensional real subspaces $A_1^q \subseteq R_1$ (`A₁ q`) and
$A_2^q \subseteq R_2$ (`A₂ q`), $q \in \mathbb{N}$, that are internal direct sum
decompositions of $R_1$ and $R_2$. Then for every $k \in \mathbb{N}$ the degree $k$ piece
(`tensorGrading A₁ A₂ k`) of the tensor product grading of $R_1 \otimes_{\mathbb{R}} R_2$ has
dimension $\sum_{p + q = k} \dim_{\mathbb{R}} A_1^p \cdot \dim_{\mathbb{R}} A_2^q$. -/
theorem finrank_tensorGrading (h₁ : DirectSum.IsInternal A₁) (h₂ : DirectSum.IsInternal A₂)
    [∀ q, FiniteDimensional ℝ (A₁ q)] [∀ q, FiniteDimensional ℝ (A₂ q)] (k : ℕ) :
    Module.finrank ℝ (tensorGrading A₁ A₂ k) =
      ∑ pq ∈ antidiagonal k, Module.finrank ℝ (A₁ pq.1) * Module.finrank ℝ (A₂ pq.2) := by
  have hB := (isInternal_prod h₁ h₂).submodule_iSupIndep
  have hfin : ∀ pq : ℕ × ℕ, FiniteDimensional ℝ
      (LinearMap.range (TensorProduct.map (A₁ pq.1).subtype (A₂ pq.2).subtype)) :=
    fun pq => inferInstance
  have e := @finrank_finset_sup_eq_sum _ _ _ _
    (fun pq : ℕ × ℕ => LinearMap.range (TensorProduct.map (A₁ pq.1).subtype (A₂ pq.2).subtype))
    hB hfin (antidiagonal k)
  rw [← tensorGrading_eq_sup] at e
  refine e.trans (Finset.sum_congr rfl fun pq _ => ?_)
  exact (LinearMap.finrank_range_of_inj (map_subtype_injective pq)).trans
    Module.finrank_tensorProduct

private theorem map_subtype_eq_zero_of_left {p q : ℕ} (h : A₁ p = ⊥) (z : A₁ p ⊗[ℝ] A₂ q) :
    TensorProduct.map (A₁ p).subtype (A₂ q).subtype z = 0 := by
  induction z using TensorProduct.inductionOn with
  | tmul a b =>
    have ha : (a : R₁) ∈ (⊥ : Submodule ℝ R₁) := h ▸ a.2
    simp [(Submodule.mem_bot ℝ).1 ha]
  | add x y hx hy => rw [map_add, hx, hy, add_zero]

private theorem map_subtype_eq_zero_of_right {p q : ℕ} (h : A₂ q = ⊥) (z : A₁ p ⊗[ℝ] A₂ q) :
    TensorProduct.map (A₁ p).subtype (A₂ q).subtype z = 0 := by
  induction z using TensorProduct.inductionOn with
  | tmul a b =>
    have hb : (b : R₂) ∈ (⊥ : Submodule ℝ R₂) := h ▸ b.2
    simp [(Submodule.mem_bot ℝ).1 hb]
  | add x y hx hy => rw [map_add, hx, hy, add_zero]

variable {r₁ r₂ : ℕ}

private theorem eq_zero_of_tensorDeg_mul (h₁ : IsPoincareDualityAlgebra A₁ r₁ deg₁)
    (h₂ : IsPoincareDualityAlgebra A₂ r₂ deg₂) {p q : ℕ} (hp : p ≤ r₁) (hq : q ≤ r₂)
    (z : A₁ p ⊗[ℝ] A₂ q)
    (hz : ∀ a' ∈ A₁ (r₁ - p), ∀ b' ∈ A₂ (r₂ - q),
      tensorDeg deg₁ deg₂ (TensorProduct.map (A₁ p).subtype (A₂ q).subtype z * (a' ⊗ₜ[ℝ] b')) = 0) :
    TensorProduct.map (A₁ p).subtype (A₂ q).subtype z = 0 := by
  have := h₁.finiteDimensional
  have := h₂.finiteDimensional
  let φ₁ : A₁ p →ₗ[ℝ] Module.Dual ℝ (A₁ (r₁ - p)) :=
    ((LinearMap.mul ℝ R₁).compl₁₂ (A₁ p).subtype (A₁ (r₁ - p)).subtype).compr₂ deg₁
  let φ₂ : A₂ q →ₗ[ℝ] Module.Dual ℝ (A₂ (r₂ - q)) :=
    ((LinearMap.mul ℝ R₂).compl₁₂ (A₂ q).subtype (A₂ (r₂ - q)).subtype).compr₂ deg₂
  have i₁ : Function.Injective φ₁ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro a ha
    exact Subtype.ext (h₁.eq_zero_of_deg_mul p hp a a.2 fun b hb => by
      simpa [φ₁] using LinearMap.congr_fun ha ⟨b, hb⟩)
  have i₂ : Function.Injective φ₂ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro a ha
    exact Subtype.ext (h₂.eq_zero_of_deg_mul q hq a a.2 fun b hb => by
      simpa [φ₂] using LinearMap.congr_fun ha ⟨b, hb⟩)
  have hD : Function.Injective
      (TensorProduct.dualDistrib ℝ _ _ ∘ₗ TensorProduct.map φ₁ φ₂) := by
    rw [← TensorProduct.toLinearMap_dualDistribEquiv, LinearMap.coe_comp]
    exact (LinearEquiv.injective _).comp (TensorProduct.map_injective_of_flat_flat _ _ i₁ i₂)
  have key : ∀ w : A₁ p ⊗[ℝ] A₂ q, ∀ a' : A₁ (r₁ - p), ∀ b' : A₂ (r₂ - q),
      (TensorProduct.dualDistrib ℝ _ _ ∘ₗ TensorProduct.map φ₁ φ₂) w (a' ⊗ₜ b') =
        tensorDeg deg₁ deg₂
          (TensorProduct.map (A₁ p).subtype (A₂ q).subtype w * ((a' : R₁) ⊗ₜ[ℝ] (b' : R₂))) := by
    intro w a' b'
    induction w using TensorProduct.inductionOn with
    | tmul a b => simp [φ₁, φ₂, TensorProduct.dualDistrib_apply]
    | add x y hx hy =>
      rw [map_add, LinearMap.add_apply, hx, hy, map_add, add_mul, map_add]
  have : (TensorProduct.dualDistrib ℝ _ _ ∘ₗ TensorProduct.map φ₁ φ₂) z = 0 :=
    TensorProduct.ext' fun a' b' => by
      rw [key, LinearMap.zero_apply]
      exact hz _ a'.2 _ b'.2
  rw [hD (this.trans (map_zero _).symm), map_zero]

/-- The tensor product of Poincaré duality algebras of dimensions `r₁` and `r₂`, graded by
`tensorGrading` and with degree `tensorDeg`, is a Poincaré duality algebra of dimension
`r₁ + r₂`. -/
theorem IsPoincareDualityAlgebra.tensorProduct (h₁ : IsPoincareDualityAlgebra A₁ r₁ deg₁)
    (h₂ : IsPoincareDualityAlgebra A₂ r₂ deg₂) :
    IsPoincareDualityAlgebra (tensorGrading A₁ A₂) (r₁ + r₂) (tensorDeg deg₁ deg₂) where
  isInternal := isInternal_tensorGrading h₁.isInternal h₂.isInternal
  one_mem := by
    simpa [Algebra.TensorProduct.one_def] using tmul_mem_tensorGrading h₁.one_mem h₂.one_mem
  mul_mem := by
    intro p q x y hx hy
    refine tensorGrading_induction (P := fun x => x * y ∈ tensorGrading A₁ A₂ (p + q))
      (by simp) (fun x x' hx hx' => by rw [add_mul]; exact add_mem hx hx')
      (fun c x hx => by rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hx) ?_ hx
    intro i j a b hij ha hb
    refine tensorGrading_induction
      (P := fun y => a ⊗ₜ[ℝ] b * y ∈ tensorGrading A₁ A₂ (p + q))
      (by simp) (fun y y' hy hy' => by rw [mul_add]; exact add_mem hy hy')
      (fun c y hy => by rw [mul_smul_comm]; exact Submodule.smul_mem _ c hy) ?_ hy
    intro i' j' c d hij' hc hd
    rw [Algebra.TensorProduct.tmul_mul_tmul,
      show p + q = (i + i') + (j + j') by omega]
    exact tmul_mem_tensorGrading (h₁.mul_mem ha hc) (h₂.mul_mem hb hd)
  finiteDimensional := by
    intro k
    have := h₁.finiteDimensional
    have := h₂.finiteDimensional
    rw [tensorGrading_eq_sup]
    infer_instance
  eq_bot_of_lt := by
    intro k hk
    rw [eq_bot_iff, tensorGrading]
    refine iSup₂_le fun pq hpq => ?_
    rintro _ ⟨z, rfl⟩
    have hpq' := mem_antidiagonal.1 hpq
    rw [Submodule.mem_bot]
    by_cases hp : r₁ < pq.1
    · exact map_subtype_eq_zero_of_left (h₁.eq_bot_of_lt _ hp) z
    · exact map_subtype_eq_zero_of_right (h₂.eq_bot_of_lt _ (by omega)) z
  deg_eq_zero := by
    intro k hk x hx
    refine tensorGrading_induction (P := fun x => tensorDeg deg₁ deg₂ x = 0) (by simp)
      (fun x y hx hy => by simp [hx, hy]) (fun c x hx => by simp [hx]) ?_ hx
    intro p q a b hpq ha hb
    rw [tensorDeg_tmul]
    by_cases hp : p = r₁
    · rw [h₂.deg_eq_zero q (by omega) b hb, mul_zero]
    · rw [h₁.deg_eq_zero p hp a ha, zero_mul]
  eq_zero_of_deg_mul := by
    intro k hk x hx hdeg
    obtain ⟨μ, rfl⟩ := (Submodule.mem_iSup_finset_iff_exists_sum _ x).1 hx
    refine Finset.sum_eq_zero fun pq hpq => ?_
    obtain ⟨p, q⟩ := pq
    have hpq' : p + q = k := mem_antidiagonal.1 hpq
    obtain ⟨z, hz⟩ := (μ (p, q)).2
    rw [← hz]
    by_cases hp : p ≤ r₁
    swap
    · exact map_subtype_eq_zero_of_left (h₁.eq_bot_of_lt p (by omega)) z
    by_cases hq : q ≤ r₂
    swap
    · exact map_subtype_eq_zero_of_right (h₂.eq_bot_of_lt q (by omega)) z
    refine eq_zero_of_tensorDeg_mul h₁ h₂ hp hq z fun a' ha' b' hb' => ?_
    have hmem : a' ⊗ₜ[ℝ] b' ∈ tensorGrading A₁ A₂ (r₁ + r₂ - k) := by
      have := tmul_mem_tensorGrading ha' hb'
      rwa [show r₁ - p + (r₂ - q) = r₁ + r₂ - k by omega] at this
    have h0 := hdeg _ hmem
    rw [Finset.sum_mul, map_sum, Finset.sum_eq_single (p, q)] at h0
    · rwa [← hz] at h0
    · rintro ⟨p', q'⟩ hmem' hne
      have hk' : p' + q' = k := mem_antidiagonal.1 hmem'
      have hp' : p' ≠ p := fun h => hne (by subst h; congr 1; omega)
      obtain ⟨z', hz'⟩ := (μ (p', q')).2
      rw [← hz']
      clear hz'
      induction z' using TensorProduct.inductionOn with
      | tmul c d =>
        simp only [TensorProduct.map_tmul, Submodule.coe_subtype,
          Algebra.TensorProduct.tmul_mul_tmul, tensorDeg_tmul]
        rw [h₁.deg_eq_zero (p' + (r₁ - p)) (by omega) _ (h₁.mul_mem c.2 ha'), zero_mul]
      | add x y hx hy => rw [map_add, add_mul, map_add, hx, hy, add_zero]
    · exact fun h => absurd hpq h

end Tensor

section Iterate

variable {R₁ R₂ R₃ : Type*} [CommRing R₁] [Algebra ℝ R₁] [CommRing R₂] [Algebra ℝ R₂]
  [CommRing R₃] [Algebra ℝ R₃]
  {A₁ : ℕ → Submodule ℝ R₁} {A₂ : ℕ → Submodule ℝ R₂} {A₃ : ℕ → Submodule ℝ R₃}
  {deg₁ : R₁ →ₗ[ℝ] ℝ} {deg₂ : R₂ →ₗ[ℝ] ℝ} {deg₃ : R₃ →ₗ[ℝ] ℝ}

/-- The associativity isomorphism `(R₁ ⊗ R₂) ⊗ R₃ ≃ R₁ ⊗ (R₂ ⊗ R₃)` maps the degree `k` piece
of the iterated tensor product grading onto the degree `k` piece of the other iterated tensor
product grading. -/
theorem map_assoc_tensorGrading (k : ℕ) :
    (tensorGrading (tensorGrading A₁ A₂) A₃ k).map
        (Algebra.TensorProduct.assoc ℝ ℝ ℝ R₁ R₂ R₃).toLinearMap =
      tensorGrading A₁ (tensorGrading A₂ A₃) k := by
  apply le_antisymm
  · rw [Submodule.map_le_iff_le_comap, tensorGrading_le_iff]
    intro p q x c hpq hx hc
    rw [Submodule.mem_comap]
    refine tensorGrading_induction
      (P := fun x => (Algebra.TensorProduct.assoc ℝ ℝ ℝ R₁ R₂ R₃).toLinearMap (x ⊗ₜ c) ∈
        tensorGrading A₁ (tensorGrading A₂ A₃) k)
      (by rw [zero_tmul, map_zero]; exact zero_mem _)
      (fun x y hx hy => by rw [add_tmul, map_add]; exact add_mem hx hy)
      (fun t x hx => by rw [← smul_tmul', map_smul]; exact Submodule.smul_mem _ t hx) ?_ hx
    intro i j a b hij ha hb
    rw [AlgEquiv.toLinearMap_apply, Algebra.TensorProduct.assoc_tmul,
      show k = i + (j + q) by omega]
    exact tmul_mem_tensorGrading ha (tmul_mem_tensorGrading hb hc)
  · rw [tensorGrading_le_iff]
    intro p q a y hpq ha hy
    refine tensorGrading_induction
      (P := fun y => a ⊗ₜ y ∈ (tensorGrading (tensorGrading A₁ A₂) A₃ k).map
        (Algebra.TensorProduct.assoc ℝ ℝ ℝ R₁ R₂ R₃).toLinearMap)
      (by rw [tmul_zero]; exact zero_mem _)
      (fun x y hx hy => by rw [tmul_add]; exact add_mem hx hy)
      (fun t y hy => by rw [tmul_smul]; exact Submodule.smul_mem _ t hy) ?_ hy
    intro i j b c hij hb hc
    refine ⟨(a ⊗ₜ b) ⊗ₜ c, ?_, by simp⟩
    rw [show k = (p + i) + j by omega]
    exact tmul_mem_tensorGrading (tmul_mem_tensorGrading ha hb) hc

/-- The associativity isomorphism `(R₁ ⊗ R₂) ⊗ R₃ ≃ R₁ ⊗ (R₂ ⊗ R₃)` intertwines the iterated
tensor product degrees. -/
theorem tensorDeg_assoc (x : (R₁ ⊗[ℝ] R₂) ⊗[ℝ] R₃) :
    tensorDeg deg₁ (tensorDeg deg₂ deg₃) (Algebra.TensorProduct.assoc ℝ ℝ ℝ R₁ R₂ R₃ x) =
      tensorDeg (tensorDeg deg₁ deg₂) deg₃ x := by
  induction x using TensorProduct.inductionOn with
  | tmul x c =>
    induction x using TensorProduct.inductionOn with
    | tmul a b => simp [mul_assoc]
    | add x y hx hy => simp only [add_tmul, map_add, hx, hy]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The commutativity isomorphism `R₁ ⊗ R₂ ≃ R₂ ⊗ R₁` maps the degree `k` piece of
`tensorGrading A₁ A₂` onto the degree `k` piece of `tensorGrading A₂ A₁`. -/
theorem map_comm_tensorGrading (k : ℕ) :
    (tensorGrading A₁ A₂ k).map (Algebra.TensorProduct.comm ℝ R₁ R₂).toLinearMap =
      tensorGrading A₂ A₁ k := by
  apply le_antisymm
  · rw [Submodule.map_le_iff_le_comap, tensorGrading_le_iff]
    intro p q a b hpq ha hb
    rw [Submodule.mem_comap, AlgEquiv.toLinearMap_apply, Algebra.TensorProduct.comm_tmul,
      ← hpq, add_comm]
    exact tmul_mem_tensorGrading hb ha
  · rw [tensorGrading_le_iff]
    intro p q b a hpq hb ha
    refine ⟨a ⊗ₜ b, ?_, by simp⟩
    rw [← hpq, add_comm]
    exact tmul_mem_tensorGrading ha hb

/-- The commutativity isomorphism `R₁ ⊗ R₂ ≃ R₂ ⊗ R₁` intertwines the tensor product degrees. -/
theorem tensorDeg_comm (x : R₁ ⊗[ℝ] R₂) :
    tensorDeg deg₂ deg₁ (Algebra.TensorProduct.comm ℝ R₁ R₂ x) = tensorDeg deg₁ deg₂ x := by
  induction x using TensorProduct.inductionOn with
  | tmul a b => simp [mul_comm]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The grading of `ℝ` concentrated in degree `0`: `unitGrading 0 = ⊤` and `unitGrading k = ⊥`
for `k ≠ 0`. -/
def unitGrading (k : ℕ) : Submodule ℝ ℝ := if k = 0 then ⊤ else ⊥

/-- The degree `0` piece of `unitGrading` is all of `ℝ`. -/
@[simp]
theorem unitGrading_zero : unitGrading 0 = ⊤ := rfl

/-- The pieces of `unitGrading` of nonzero degree are zero. -/
theorem unitGrading_of_ne_zero {k : ℕ} (hk : k ≠ 0) : unitGrading k = ⊥ := by
  simp [unitGrading, hk]

/-- `ℝ`, graded by `unitGrading` and with the identity as degree, is a Poincaré duality algebra
of dimension `0`. -/
theorem isPoincareDualityAlgebra_unitGrading :
    IsPoincareDualityAlgebra unitGrading 0 (LinearMap.id : ℝ →ₗ[ℝ] ℝ) where
  isInternal := by
    rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
    refine ⟨fun i => ?_, eq_top_iff.2 (le_iSup_of_le 0 le_rfl)⟩
    rcases eq_or_ne i 0 with rfl | hi
    · have : (⨆ (j : ℕ) (_ : j ≠ 0), unitGrading j) = ⊥ := by
        simp only [iSup_eq_bot]
        exact fun j hj => unitGrading_of_ne_zero hj
      rw [this]
      exact disjoint_bot_right
    · rw [unitGrading_of_ne_zero hi]
      exact disjoint_bot_left
  one_mem := by simp
  mul_mem := by
    intro p q a b ha hb
    rcases eq_or_ne q 0 with rfl | hq
    · rcases eq_or_ne p 0 with rfl | hp
      · simp
      · rw [unitGrading_of_ne_zero hp, Submodule.mem_bot] at ha
        simp [ha]
    · rw [unitGrading_of_ne_zero hq, Submodule.mem_bot] at hb
      simp [hb]
  finiteDimensional := fun _ => inferInstance
  eq_bot_of_lt := fun q hq => unitGrading_of_ne_zero (by omega)
  deg_eq_zero := by
    intro q hq a ha
    rw [unitGrading_of_ne_zero hq, Submodule.mem_bot] at ha
    simp [ha]
  eq_zero_of_deg_mul := by
    intro q hq a _ h
    simpa using h 1 (by simp)

/-- The isomorphism `R ⊗ ℝ ≃ R` maps the degree `k` piece of `tensorGrading A unitGrading`
onto `A k`. -/
theorem map_rid_tensorGrading (k : ℕ) :
    (tensorGrading A₁ unitGrading k).map (Algebra.TensorProduct.rid ℝ ℝ R₁).toLinearMap =
      A₁ k := by
  apply le_antisymm
  · rw [Submodule.map_le_iff_le_comap, tensorGrading_le_iff]
    intro p q a t hpq ha ht
    rw [Submodule.mem_comap, AlgEquiv.toLinearMap_apply, Algebra.TensorProduct.rid_tmul]
    rcases eq_or_ne q 0 with rfl | hq
    · rw [← hpq, add_zero]
      exact Submodule.smul_mem _ t ha
    · rw [unitGrading_of_ne_zero hq, Submodule.mem_bot] at ht
      simp [ht]
  · intro a ha
    refine ⟨a ⊗ₜ 1, ?_, by simp⟩
    simpa using tmul_mem_tensorGrading (A₂ := unitGrading) ha (q := 0) (by simp)

/-- The isomorphism `R ⊗ ℝ ≃ R` intertwines `tensorDeg deg LinearMap.id` and `deg`. -/
theorem tensorDeg_rid (x : R₁ ⊗[ℝ] ℝ) :
    deg₁ (Algebra.TensorProduct.rid ℝ ℝ R₁ x) = tensorDeg deg₁ LinearMap.id x := by
  induction x using TensorProduct.inductionOn with
  | tmul a t => simp [mul_comm]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The isomorphism `ℝ ⊗ R ≃ R` maps the degree `k` piece of `tensorGrading unitGrading A`
onto `A k`. -/
theorem map_lid_tensorGrading (k : ℕ) :
    (tensorGrading unitGrading A₁ k).map (Algebra.TensorProduct.lid ℝ R₁).toLinearMap =
      A₁ k := by
  apply le_antisymm
  · rw [Submodule.map_le_iff_le_comap, tensorGrading_le_iff]
    intro p q t a hpq ht ha
    rw [Submodule.mem_comap, AlgEquiv.toLinearMap_apply, Algebra.TensorProduct.lid_tmul]
    rcases eq_or_ne p 0 with rfl | hp
    · rw [← hpq, zero_add]
      exact Submodule.smul_mem _ t ha
    · rw [unitGrading_of_ne_zero hp, Submodule.mem_bot] at ht
      simp [ht]
  · intro a ha
    refine ⟨1 ⊗ₜ a, ?_, by simp⟩
    simpa using tmul_mem_tensorGrading (A₁ := unitGrading) (p := 0) (by simp) ha

/-- The isomorphism `ℝ ⊗ R ≃ R` intertwines `tensorDeg LinearMap.id deg` and `deg`. -/
theorem tensorDeg_lid (x : ℝ ⊗[ℝ] R₁) :
    deg₁ (Algebra.TensorProduct.lid ℝ R₁ x) = tensorDeg LinearMap.id deg₁ x := by
  induction x using TensorProduct.inductionOn with
  | tmul t a => simp
  | add x y hx hy => simp only [map_add, hx, hy]

end Iterate

end MathlibExt.RingTheory.PoincareDuality
