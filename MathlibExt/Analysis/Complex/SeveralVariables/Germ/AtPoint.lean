/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Complex.SeveralVariables.Germ.OneVariable

/-!
# Convergent power series germs at a point of `ℂⁿ`

For `a : Fin n → ℂ`, `holomorphicGermsAt a` is the subring of germs at `a` of functions
`ℂⁿ → ℂ` analytic at `a`, the ring `𝒪_{ℂⁿ,a}` of convergent power series germs at `a`. Translation
by `a` is a ring isomorphism `holomorphicGermsAt.equivAtZero a : 𝒪_{ℂⁿ,a} ≃+* 𝒪ₙ` with the ring of
germs at the origin `𝒪ₙ = holomorphicGerms n`, which is the case `a = 0`
(`holomorphicGermsAt_zero`, `holomorphicGermsAt.coe_equivAtZero_zero`). So the results proved at
the origin hold at every point: `𝒪_{ℂⁿ,a}` is a local Noetherian unique factorization domain,
and a discrete valuation ring when `n = 1`.

## Main declarations

* `MathlibExt.SeveralComplexVariables.holomorphicGermsAt`.
* `MathlibExt.SeveralComplexVariables.holomorphicGermsAt.equivAtZero`.
* Instances `IsLocalRing`, `IsDomain`, `IsNoetherianRing`, `UniqueFactorizationMonoid` for
  `holomorphicGermsAt a`, and `IsPrincipalIdealRing`, `IsDiscreteValuationRing` for
  `a : Fin 1 → ℂ`.

## References

* D. Huybrechts, *Complex Geometry: An Introduction*, Section 1.1.
* Adapted from Lean code by co-author Tsutomu Okano (toskua), his original work, which is not
  publicly available.
-/

@[expose] public noncomputable section

open Filter Topology

namespace MathlibExt.SeveralComplexVariables

variable {n : ℕ}

/-- The ring `𝒪_{ℂⁿ,a}` of convergent power series germs at `a`: germs at `a` of functions
analytic at `a`. -/
def holomorphicGermsAt (a : Fin n → ℂ) : Subring (Germ (𝓝 a) ℂ) where
  carrier := {g | ∃ f : (Fin n → ℂ) → ℂ, AnalyticAt ℂ f a ∧ (f : Germ (𝓝 a) ℂ) = g}
  zero_mem' := ⟨0, analyticAt_const, Germ.coe_zero⟩
  one_mem' := ⟨1, analyticAt_const, Germ.coe_one⟩
  add_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨f + g, hf.add hg, Germ.coe_add f g⟩
  mul_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨f * g, hf.mul hg, Germ.coe_mul f g⟩
  neg_mem' := by
    rintro _ ⟨f, hf, rfl⟩
    exact ⟨-f, hf.neg, Germ.coe_neg f⟩

theorem mem_holomorphicGermsAt {a : Fin n → ℂ} {g : Germ (𝓝 a) ℂ} :
    g ∈ holomorphicGermsAt a ↔ ∃ f : (Fin n → ℂ) → ℂ, AnalyticAt ℂ f a ∧ (f : Germ (𝓝 a) ℂ) = g :=
  Iff.rfl

/-- The germs at the origin are the case `a = 0`. -/
theorem holomorphicGermsAt_zero : holomorphicGermsAt (0 : Fin n → ℂ) = holomorphicGerms n :=
  rfl

namespace holomorphicGermsAt

private theorem tendsto_add_translate (a : Fin n → ℂ) : Tendsto (fun z => z + a) (𝓝 0) (𝓝 a) :=
  (continuous_id.add continuous_const).tendsto' 0 a (zero_add a)

private theorem tendsto_sub_translate (a : Fin n → ℂ) : Tendsto (fun z => z - a) (𝓝 a) (𝓝 0) :=
  (continuous_id.sub continuous_const).tendsto' a 0 (sub_self a)

private theorem compTendsto_mul {α γ : Type*} {l : Filter α} {lc : Filter γ} (F G : Germ l ℂ)
    {τ : γ → α} (hτ : Tendsto τ lc l) :
    (F * G).compTendsto τ hτ = F.compTendsto τ hτ * G.compTendsto τ hτ :=
  Germ.inductionOn₂ F G fun _ _ => rfl

private theorem compTendsto_add {α γ : Type*} {l : Filter α} {lc : Filter γ} (F G : Germ l ℂ)
    {τ : γ → α} (hτ : Tendsto τ lc l) :
    (F + G).compTendsto τ hτ = F.compTendsto τ hτ + G.compTendsto τ hτ :=
  Germ.inductionOn₂ F G fun _ _ => rfl

private theorem compTendsto_mem {a b : Fin n → ℂ} {τ : (Fin n → ℂ) → Fin n → ℂ}
    (hτa : AnalyticAt ℂ τ b) (hτb : τ b = a) (hτ : Tendsto τ (𝓝 b) (𝓝 a))
    {g : Germ (𝓝 a) ℂ} (hg : g ∈ holomorphicGermsAt a) :
    g.compTendsto τ hτ ∈ holomorphicGermsAt b := by
  obtain ⟨f, hf, rfl⟩ := hg
  exact ⟨f ∘ τ, AnalyticAt.comp (by rwa [hτb]) hτa, (Germ.coe_compTendsto f hτ).symm⟩

/-- If `τ` tends to `l` along `l` and `τ x = x` for every `x`, precomposing a germ at `l` with
`τ` leaves it unchanged. -/
private theorem compTendsto_eq_self {α : Type*} {l : Filter α} (F : Germ l ℂ) {τ : α → α}
    (hτ : Tendsto τ l l) (h : ∀ x, τ x = x) : F.compTendsto τ hτ = F := by
  obtain rfl : τ = id := funext h
  exact Germ.inductionOn F fun _ => rfl

private theorem compTendsto_sub_add (a : Fin n → ℂ) (F : Germ (𝓝 a) ℂ) :
    (F.compTendsto _ (tendsto_add_translate a)).compTendsto _ (tendsto_sub_translate a) = F :=
  Germ.inductionOn F fun f => compTendsto_eq_self (f : Germ (𝓝 a) ℂ)
    ((tendsto_add_translate a).comp (tendsto_sub_translate a)) fun z => sub_add_cancel z a

private theorem compTendsto_add_sub (a : Fin n → ℂ) (F : Germ (𝓝 (0 : Fin n → ℂ)) ℂ) :
    (F.compTendsto _ (tendsto_sub_translate a)).compTendsto _ (tendsto_add_translate a) = F :=
  Germ.inductionOn F fun f => compTendsto_eq_self (f : Germ (𝓝 (0 : Fin n → ℂ)) ℂ)
    ((tendsto_sub_translate a).comp (tendsto_add_translate a)) fun z => add_sub_cancel_right z a

/-- Translation by `a` identifies the convergent germs at `a` with the convergent germs at the
origin: a germ at `a` of `f` corresponds to the germ at `0` of `z ↦ f (z + a)`. -/
@[no_expose]
def equivAtZero (a : Fin n → ℂ) : holomorphicGermsAt a ≃+* holomorphicGerms n where
  toFun g := ⟨(g : Germ (𝓝 a) ℂ).compTendsto _ (tendsto_add_translate a),
    compTendsto_mem (b := 0) (analyticAt_id.add analyticAt_const) (zero_add a) _ g.2⟩
  invFun g := ⟨(g : Germ (𝓝 (0 : Fin n → ℂ)) ℂ).compTendsto _ (tendsto_sub_translate a),
    compTendsto_mem (analyticAt_id.sub analyticAt_const) (sub_self a) _ g.2⟩
  left_inv g := Subtype.ext (compTendsto_sub_add a g)
  right_inv g := Subtype.ext (compTendsto_add_sub a g)
  map_mul' _ _ := Subtype.ext (compTendsto_mul _ _ (tendsto_add_translate a))
  map_add' _ _ := Subtype.ext (compTendsto_add _ _ (tendsto_add_translate a))

/-- The germ at `a` of `f` corresponds to the germ at `0` of `z ↦ f (z + a)`. -/
theorem coe_equivAtZero_mk {a : Fin n → ℂ} {f : (Fin n → ℂ) → ℂ} (hf : AnalyticAt ℂ f a) :
    ((equivAtZero a ⟨f, f, hf, rfl⟩ : holomorphicGerms n) : Germ (𝓝 (0 : Fin n → ℂ)) ℂ) =
      ((fun z => f (z + a) : (Fin n → ℂ) → ℂ) : Germ (𝓝 (0 : Fin n → ℂ)) ℂ) := by
  exact Germ.coe_compTendsto f (tendsto_add_translate a)

/-- At the origin, translation is the identity on germs. -/
theorem coe_equivAtZero_zero (g : holomorphicGermsAt (0 : Fin n → ℂ)) :
    ((equivAtZero 0 g : holomorphicGerms n) : Germ (𝓝 (0 : Fin n → ℂ)) ℂ) =
      (g : Germ (𝓝 (0 : Fin n → ℂ)) ℂ) := by
  obtain ⟨G, hG⟩ := g
  exact compTendsto_eq_self G (tendsto_add_translate 0) add_zero

instance instIsDomain (a : Fin n → ℂ) : IsDomain (holomorphicGermsAt a) :=
  (equivAtZero a).toMulEquiv.isDomain (holomorphicGerms n)

instance instIsLocalRing (a : Fin n → ℂ) : IsLocalRing (holomorphicGermsAt a) :=
  (equivAtZero a).symm.isLocalRing

instance instIsNoetherianRing (a : Fin n → ℂ) : IsNoetherianRing (holomorphicGermsAt a) :=
  isNoetherianRing_of_ringEquiv _ (equivAtZero a).symm

instance instUniqueFactorizationMonoid (a : Fin n → ℂ) :
    UniqueFactorizationMonoid (holomorphicGermsAt a) :=
  (equivAtZero a).symm.toMulEquiv.uniqueFactorizationMonoid inferInstance

instance instIsPrincipalIdealRing (a : Fin 1 → ℂ) : IsPrincipalIdealRing (holomorphicGermsAt a) :=
  IsPrincipalIdealRing.of_surjective (equivAtZero a).symm (equivAtZero a).symm.surjective

/-- In one variable, the ring of convergent germs at any point is a discrete valuation ring. -/
instance instIsDiscreteValuationRing (a : Fin 1 → ℂ) :
    IsDiscreteValuationRing (holomorphicGermsAt a) where
  not_a_field' h := by
    set x := (equivAtZero a).symm holomorphicGerms.z1
    have hx0 : x ≠ 0 := fun hx => holomorphicGerms.z1_ne_zero (n := 0)
      ((equivAtZero a).symm.injective (hx.trans (map_zero _).symm))
    have hxu : ¬IsUnit x := fun hu => by
      have := hu.map (equivAtZero a)
      rw [RingEquiv.apply_symm_apply] at this
      exact (IsLocalRing.mem_maximalIdeal _).1 (holomorphicGerms.z1_mem_maximalIdeal (n := 0)) this
    have hxm : x ∈ IsLocalRing.maximalIdeal (holomorphicGermsAt a) :=
      (IsLocalRing.mem_maximalIdeal _).2 hxu
    rw [h, Submodule.mem_bot] at hxm
    exact hx0 hxm

end holomorphicGermsAt

end MathlibExt.SeveralComplexVariables
