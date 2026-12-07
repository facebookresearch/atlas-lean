/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Hilbert90
public import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Tactic

/-!
# Hilbert's Theorem 90 for infinite Galois extensions

Let `L/K` be a Galois extension of fields, finite or infinite, and give `Gal(L/K)` the Krull
topology. Every multiplicative `1`-cocycle `f : Gal(L/K) → Lˣ` that is locally constant, that is,
continuous for the discrete topology on `Lˣ`, is a coboundary
(`groupCohomology.isMulCoboundary₁_of_isMulCocycle₁_of_isLocallyConstant`). This is the cocycle
form of `H¹(Gal(L/K), Lˣ) = 1` for the cohomology of the profinite group `Gal(L/K)` with
coefficients in the discrete module `Lˣ`.

The cocycle is `1` on the open subgroup `Gal(L/E)` of a finite normal subextension `E/K`. Then it is
constant on the cosets of `Gal(L/E)`, its values lie in `E`, and it descends to a cocycle of the
finite Galois group `Gal(E/K)` with values in `Eˣ`, which is a coboundary by Mathlib's
`groupCohomology.isMulCoboundary₁_of_isMulCocycle₁_of_aut_to_units`.

## Main results

* `groupCohomology.isMulCoboundary₁_of_isMulCocycle₁_of_isLocallyConstant`
-/

@[expose] public section

namespace groupCohomology

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

-- A `1`-cocycle that is `1` on a subgroup `N` is constant on the left cosets of `N`.
private lemma eq_of_inv_mul_mem {f : Gal(L/K) → Lˣ} (hf : IsMulCocycle₁ f)
    {N : Subgroup Gal(L/K)} (h1 : ∀ n ∈ N, f n = 1) {σ τ : Gal(L/K)} (h : σ⁻¹ * τ ∈ N) :
    f τ = f σ := by
  have := hf σ (σ⁻¹ * τ)
  rw [mul_inv_cancel_left, h1 _ h, smul_one, one_mul] at this
  exact this

-- The values of a `1`-cocycle that is `1` on a normal subgroup `N` are fixed by `N`.
private lemma smul_eq_of_mem {f : Gal(L/K) → Lˣ} (hf : IsMulCocycle₁ f)
    {N : Subgroup Gal(L/K)} [hN : N.Normal] (h1 : ∀ n ∈ N, f n = 1) (σ : Gal(L/K))
    {n : Gal(L/K)} (hn : n ∈ N) : n • f σ = f σ := by
  have h := hf n σ
  rw [h1 n hn, mul_one] at h
  have h2 : f (n * σ) = f σ :=
    eq_of_inv_mul_mem hf h1 (by simpa [mul_assoc] using hN.conj_mem n hn σ⁻¹)
  exact h.symm.trans h2

/-- **Hilbert's Theorem 90 for Galois extensions, in cocycle form.** Let `L/K` be a Galois
extension, finite or infinite, with the Krull topology on `Gal(L/K)`. Every locally constant
multiplicative `1`-cocycle `f : Gal(L/K) → Lˣ` is a coboundary: `f σ = σ x / x` for some
`x : Lˣ`. -/
theorem isMulCoboundary₁_of_isMulCocycle₁_of_isLocallyConstant [IsGalois K L]
    (f : Gal(L/K) → Lˣ) (hf : IsMulCocycle₁ f) (hlc : IsLocallyConstant f) :
    IsMulCoboundary₁ f := by
  classical
  -- a finite normal subextension `E` with `f = 1` on `Gal(L/E)`
  have hopen : {σ : Gal(L/K) | f σ = 1} ∈ nhds (1 : Gal(L/K)) :=
    (hlc.isOpen_fiber 1).mem_nhds (map_one_of_isMulCocycle₁ hf)
  obtain ⟨E, hEfin, hEnorm, hEsub⟩ := (krullTopology_mem_nhds_one_iff_of_normal K L _).1 hopen
  have : FiniteDimensional K E := hEfin
  have : Normal K E := hEnorm
  have hr : Function.Surjective (AlgEquiv.restrictNormalHom (F := K) (K₁ := L) E) :=
    AlgEquiv.restrictNormalHom_surjective (F := K) (K₁ := E) L
  have hker : (AlgEquiv.restrictNormalHom (F := K) (K₁ := L) E).ker = E.fixingSubgroup :=
    IntermediateField.restrictNormalHom_ker E
  have h1 : ∀ n ∈ (AlgEquiv.restrictNormalHom (F := K) (K₁ := L) E).ker, f n = 1 :=
    fun n hn => hEsub (hker ▸ hn)
  -- `f` is constant on the fibres of the restriction to `E`
  have hfib : ∀ σ τ : Gal(L/K), AlgEquiv.restrictNormalHom E σ = AlgEquiv.restrictNormalHom E τ →
      f σ = f τ := fun σ τ h =>
    (eq_of_inv_mul_mem hf h1 (by rw [MonoidHom.mem_ker, map_mul, map_inv, h, inv_mul_cancel])).symm
  -- the values of `f` lie in `E`
  have hval : ∀ σ : Gal(L/K), (f σ : L) ∈ E := fun σ => by
    rw [← InfiniteGalois.fixedField_fixingSubgroup E, IntermediateField.mem_fixedField_iff]
    intro n hn
    have hn' : n ∈ (AlgEquiv.restrictNormalHom (F := K) (K₁ := L) E).ker := by
      rw [hker]
      exact hn
    exact congrArg Units.val (smul_eq_of_mem hf h1 σ hn')
  -- the descended cocycle on `Gal(E/K)`
  let s : Gal(E/K) → Gal(L/K) := Function.surjInv hr
  have hs : ∀ τ, AlgEquiv.restrictNormalHom E (s τ) = τ := Function.surjInv_eq hr
  have key : ∀ (τ : Gal(E/K)) (x : E), ((τ x : E) : L) = s τ (x : L) := fun τ x => by
    have := AlgEquiv.restrictNormalHom_apply E (s τ) x
    rw [hs τ] at this
    exact this
  let g : Gal(E/K) → Eˣ := fun τ =>
    Units.mk0 ⟨(f (s τ) : L), hval (s τ)⟩ fun h => (f (s τ)).ne_zero (congrArg Subtype.val h)
  have hg : ∀ τ, ((g τ : E) : L) = f (s τ) := fun τ => rfl
  have hgc : IsMulCocycle₁ g := by
    intro τ₁ τ₂
    apply Units.ext
    apply Subtype.ext
    have e1 : f (s (τ₁ * τ₂)) = f (s τ₁ * s τ₂) := hfib _ _ (by rw [map_mul, hs, hs, hs])
    have e2 := congrArg Units.val (hf (s τ₁) (s τ₂))
    rw [Units.val_mul] at e2
    change (f (s (τ₁ * τ₂)) : L) = (((τ₁ (g τ₂ : E)) * (g τ₁ : E) : E) : L)
    rw [MulMemClass.coe_mul, key, hg, hg, e1, e2]
    rfl
  obtain ⟨x, hx⟩ := isMulCoboundary₁_of_isMulCocycle₁_of_aut_to_units g hgc
  refine ⟨Units.map (algebraMap E L : E →* L) x, fun σ => ?_⟩
  apply Units.ext
  have h := congrArg (fun u : Eˣ => ((u : E) : L)) (hx (AlgEquiv.restrictNormalHom E σ))
  have hfσ : f (s (AlgEquiv.restrictNormalHom E σ)) = f σ := hfib _ _ (hs _)
  have h' : (((AlgEquiv.restrictNormalHom E σ) (x : E) : E) : L) / ((x : E) : L) = (f σ : L) := by
    rw [← hfσ, ← hg, ← h, Units.val_div_eq_div_val, IntermediateField.coe_div]
    rfl
  rw [AlgEquiv.restrictNormalHom_apply] at h'
  rw [Units.val_div_eq_div_val, ← h']
  rfl

end groupCohomology
