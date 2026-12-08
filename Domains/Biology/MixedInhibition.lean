/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.MichaelisMenten
public import MathlibExt.Dynamics.PolynomialNetworks.Deficiency
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Mixed-inhibition mechanism

The mixed (two-site) inhibition mechanism adds to competitive inhibition the dead-end step
`ES + I ⇌ ESI`: the inhibitor binds both the free enzyme and the enzyme–substrate complex,
and neither inhibitor complex makes product. The network `mixedNetwork` is the restricted
mechanism with no step `EI + S ⇌ ESI` and no product-forming step from `ESI`. With
`k₄ = kb₄ = 0` and `z ≡ 0` it is the competitive mechanism, and with `k₃ = kb₃ = 0` and
`y ≡ 0` the uncompetitive mechanism; these special cases are not formalized here.

This module defines the seven species (`Species`), the seven reactions (`Reaction`), the
source and product complexes (`mixedSrc`, `mixedProd`), the network (`mixedNetwork`) with
its rate constants (`mixedRates`), the component rates (`inhibitorRate`, `esComplexRate`,
`eiComplexRate`, `esiComplexRate`, `enzymeRate`), the dissociation constants (`dissocEI`,
`dissocESI`), the complex `EI + S` of the excluded binding step (`cxEIplusS`) and the
inhibitor complexes `ESI` and `EI` (`cxESI`, `cxEI`), and proves that,
for rate constants `k₁, k₂, k₃, kb₃, k₄, kb₄ > 0` and `kb ≥ 0`, all seven components of
the mass-action vector field of `mixedNetwork` equal the mixed-inhibition system, that
the network has no step `EI + S ⇌ ESI` in either direction, that no reaction from `ESI`
or `EI` produces `P`, and the formulas `michaelisConstant k₁ kb k₂ = (kb + k₂) / k₁`,
`dissocEI k₃ kb₃ = kb₃ / k₃` and `dissocESI k₄ kb₄ = kb₄ / k₄`
(`massActionField_mixedNetwork`).

Sources: A. Pesaresi, "Mixed and non-competitive enzyme inhibition: underlying mechanisms
and mechanistic irrelevance of the formal two-site model", Journal of Enzyme Inhibition
and Medicinal Chemistry 38(1) (2023) 2245168, Introduction and Results Cases I and IV,
https://doi.org/10.1080/14756366.2023.2245168; J. Eilertsen, S. Schnell and S. Walcher,
Bulletin of Mathematical Biology 85 (2023) article 48,
https://doi.org/10.1007/s11538-023-01150-7 (the uncompetitive special case; locators from
arXiv:2211.10836v2, Section 6.2, Eqs. (64) and (65),
https://arxiv.org/abs/2211.10836v2).
-/

@[expose] public section

namespace WantedExt.Biology.MixedInhibitionWanted

open MathlibExt.Biology.Dynamics.ComplexBalanced
open MathlibExt.Biology.Dynamics.MichaelisMenten (michaelisConstant substrateRate)

/-- The seven species: substrate `S`, inhibitor `I`, free enzyme `E`,
enzyme–substrate complex `ES`, dead-end enzyme–inhibitor complex `EI`, dead-end
ternary complex `ESI`, product `P`. -/
inductive Species
  | S | I | E | ES | EI | ESI | P
  deriving DecidableEq, Repr

instance : Fintype Species where
  elems := {Species.S, Species.I, Species.E, Species.ES, Species.EI, Species.ESI, Species.P}
  complete := by intro x; cases x <;> simp

/-- The seven reactions: `E + S → ES` (`bindS`), `ES → E + S` (`unbindS`),
`ES → E + P` (`catalyze`), `E + I → EI` (`bindI`), `EI → E + I` (`unbindI`),
`ES + I → ESI` (`bindESI`), `ESI → ES + I` (`unbindESI`). -/
inductive Reaction
  | bindS | unbindS | catalyze | bindI | unbindI | bindESI | unbindESI
  deriving DecidableEq, Repr

instance : Fintype Reaction where
  elems := {Reaction.bindS, Reaction.unbindS, Reaction.catalyze, Reaction.bindI,
    Reaction.unbindI, Reaction.bindESI, Reaction.unbindESI}
  complete := by intro x; cases x <;> simp

/-- Source complexes of the seven reactions: `E + S`, `ES`, `ES`, `E + I`, `EI`,
`ES + I`, `ESI`, in reaction order. -/
def mixedSrc : Reaction → Species → ℕ
  | .bindS, s => if s = .E ∨ s = .S then 1 else 0
  | .unbindS, s => if s = .ES then 1 else 0
  | .catalyze, s => if s = .ES then 1 else 0
  | .bindI, s => if s = .E ∨ s = .I then 1 else 0
  | .unbindI, s => if s = .EI then 1 else 0
  | .bindESI, s => if s = .ES ∨ s = .I then 1 else 0
  | .unbindESI, s => if s = .ESI then 1 else 0

/-- Product complexes of the seven reactions: `ES`, `E + S`, `E + P`, `EI`, `E + I`,
`ESI`, `ES + I`, in reaction order. -/
def mixedProd : Reaction → Species → ℕ
  | .bindS, s => if s = .ES then 1 else 0
  | .unbindS, s => if s = .E ∨ s = .S then 1 else 0
  | .catalyze, s => if s = .E ∨ s = .P then 1 else 0
  | .bindI, s => if s = .EI then 1 else 0
  | .unbindI, s => if s = .E ∨ s = .I then 1 else 0
  | .bindESI, s => if s = .ESI then 1 else 0
  | .unbindESI, s => if s = .ES ∨ s = .I then 1 else 0

/-- The restricted mixed-inhibition reaction network on the seven species, with the seven
reactions `E + S → ES`, `ES → E + S`, `ES → E + P`, `E + I → EI`, `EI → E + I`,
`ES + I → ESI`, `ESI → ES + I`. Exactly these seven: no step `EI + S ⇌ ESI` and no
product-forming step from `ESI` (see `massActionField_mixedNetwork`). -/
def mixedNetwork : ReactionNetwork Species Reaction :=
  ⟨mixedSrc, mixedProd⟩

/-- Rate constants `k₁, k₋₁, k₂, k₃, k₋₃, k₄, k₋₄` (`k₁`, `kb`, `k₂`, `k₃`, `kb₃`, `k₄`,
`kb₄` in Lean) for the seven reactions, in reaction order. -/
def mixedRates (k₁ kb k₂ k₃ kb₃ k₄ kb₄ : ℝ) : Reaction → ℝ
  | .bindS => k₁
  | .unbindS => kb
  | .catalyze => k₂
  | .bindI => k₃
  | .unbindI => kb₃
  | .bindESI => k₄
  | .unbindESI => kb₄

/-- Inhibitor rate `i' = -k₃ e i + kb₃ y - k₄ c i + kb₄ z`. Concentration arguments in
species order. -/
def inhibitorRate (k₃ kb₃ k₄ kb₄ i e c y z : ℝ) : ℝ :=
  -k₃ * e * i + kb₃ * y - k₄ * c * i + kb₄ * z

/-- Enzyme–substrate complex rate `c' = k₁ e s - (kb + k₂) c - k₄ c i + kb₄ z`.
Concentration arguments in species order. -/
def esComplexRate (k₁ kb k₂ k₄ kb₄ s i e c z : ℝ) : ℝ :=
  k₁ * e * s - (kb + k₂) * c - k₄ * c * i + kb₄ * z

/-- Enzyme–inhibitor complex rate `y' = k₃ e i - kb₃ y`. Concentration arguments in
species order. -/
def eiComplexRate (k₃ kb₃ i e y : ℝ) : ℝ :=
  k₃ * e * i - kb₃ * y

/-- Ternary complex rate `z' = k₄ c i - kb₄ z`. Concentration arguments in species
order. -/
def esiComplexRate (k₄ kb₄ i c z : ℝ) : ℝ :=
  k₄ * c * i - kb₄ * z

/-- Free-enzyme rate `e' = -c' - y' - z'`, from the complex rates above. Concentration
arguments in species order. -/
def enzymeRate (k₁ kb k₂ k₃ kb₃ k₄ kb₄ s i e c y z : ℝ) : ℝ :=
  -(esComplexRate k₁ kb k₂ k₄ kb₄ s i e c z) - eiComplexRate k₃ kb₃ i e y -
    esiComplexRate k₄ kb₄ i c z

/-- Dissociation constant `K_EI = kb₃ / k₃` of `EI` into `E + I`. -/
noncomputable def dissocEI (k₃ kb₃ : ℝ) : ℝ :=
  kb₃ / k₃

/-- Dissociation constant `K_ESI = kb₄ / k₄` of `ESI` into `ES + I`. -/
noncomputable def dissocESI (k₄ kb₄ : ℝ) : ℝ :=
  kb₄ / k₄

/-- The complex `EI + S` (one `EI` and one `S`): the excluded binding step. -/
def cxEIplusS : Species → ℕ :=
  fun q => if q = Species.EI ∨ q = Species.S then 1 else 0

/-- The complex `ESI` (one `ESI`). -/
def cxESI : Species → ℕ :=
  fun q => if q = Species.ESI then 1 else 0

/-- The complex `EI` (one `EI`). -/
def cxEI : Species → ℕ :=
  fun q => if q = Species.EI then 1 else 0

/-- The network's source map is `mixedSrc`. -/
private theorem mixedNetwork_src : mixedNetwork.src = mixedSrc := rfl

/-- The network's product map is `mixedProd`. -/
private theorem mixedNetwork_prod : mixedNetwork.prod = mixedProd := rfl

/-- A sum over all seven reactions, expanded. -/
private theorem sum_univ_reaction (f : Reaction → ℝ) :
    ∑ r, f r =
      f .bindS + f .unbindS + f .catalyze + f .bindI + f .unbindI + f .bindESI +
        f .unbindESI := by
  have h : (Finset.univ : Finset Reaction) =
      {.bindS, .unbindS, .catalyze, .bindI, .unbindI, .bindESI, .unbindESI} := rfl
  rw [h, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

/-- A product over all seven species, expanded. -/
private theorem prod_univ_species (f : Species → ℝ) :
    ∏ s, f s = f .S * f .I * f .E * f .ES * f .EI * f .ESI * f .P := by
  have h : (Finset.univ : Finset Species) =
      {.S, .I, .E, .ES, .EI, .ESI, .P} := rfl
  rw [h, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
  ring

set_option linter.unusedVariables false in
/-- **Mixed-inhibition mass-action field.** With real rate constants `k₁, kb, k₂, k₃, kb₃,
k₄, kb₄` (`kb = k₋₁`, `kb₃ = k₋₃`, `kb₄ = k₋₄`), in the model `k₁, k₂, k₃, kb₃, k₄,
kb₄ > 0` and `kb ≥ 0`, the mass-action vector field of `mixedNetwork` is exactly the
system `s' = -k₁ e s + kb c`, `i' = -k₃ e i + kb₃ y - k₄ c i + kb₄ z`, `p' = k₂ c`,
`c' = k₁ e s - (kb + k₂) c - k₄ c i + kb₄ z`, `y' = k₃ e i - kb₃ y`,
`z' = k₄ c i - kb₄ z`, `e' = -c' - y' - z'`. Moreover the restricted mechanism has no
step `EI + S ⇌ ESI` in either direction, and neither inhibitor complex makes product:
no reaction from `ESI` or from `EI` produces `P`. The mechanism's Michaelis constant is
`michaelisConstant k₁ kb k₂ = (kb + k₂) / k₁`; its inhibitor dissociation constants are
`dissocEI k₃ kb₃ = kb₃ / k₃` and `dissocESI k₄ kb₄ = kb₄ / k₄`.

Sources: A. Pesaresi, "Mixed and non-competitive enzyme inhibition: underlying mechanisms
and mechanistic irrelevance of the formal two-site model", Journal of Enzyme Inhibition
and Medicinal Chemistry 38(1) (2023) 2245168, Introduction and Results Cases I and IV,
https://doi.org/10.1080/14756366.2023.2245168; J. Eilertsen, S. Schnell and S. Walcher,
Bulletin of Mathematical Biology 85 (2023) article 48,
https://doi.org/10.1007/s11538-023-01150-7 (the uncompetitive special case; locators from
arXiv:2211.10836v2, Section 6.2, Eqs. (64) and (65),
https://arxiv.org/abs/2211.10836v2). -/
public theorem massActionField_mixedNetwork (k₁ kb k₂ k₃ kb₃ k₄ kb₄ : ℝ)
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hk₃ : 0 < k₃) (hkb₃ : 0 < kb₃)
    (hk₄ : 0 < k₄) (hkb₄ : 0 < kb₄) (hkb : 0 ≤ kb)
    (x : Species → ℝ) :
    (mixedNetwork.massActionField (mixedRates k₁ kb k₂ k₃ kb₃ k₄ kb₄) x) Species.S =
      substrateRate k₁ kb (x Species.S) (x Species.ES) (x Species.E) ∧
    (mixedNetwork.massActionField (mixedRates k₁ kb k₂ k₃ kb₃ k₄ kb₄) x) Species.I =
      inhibitorRate k₃ kb₃ k₄ kb₄ (x Species.I) (x Species.E) (x Species.ES)
        (x Species.EI) (x Species.ESI) ∧
    (mixedNetwork.massActionField (mixedRates k₁ kb k₂ k₃ kb₃ k₄ kb₄) x) Species.E =
      enzymeRate k₁ kb k₂ k₃ kb₃ k₄ kb₄ (x Species.S) (x Species.I) (x Species.E)
        (x Species.ES) (x Species.EI) (x Species.ESI) ∧
    (mixedNetwork.massActionField (mixedRates k₁ kb k₂ k₃ kb₃ k₄ kb₄) x) Species.ES =
      esComplexRate k₁ kb k₂ k₄ kb₄ (x Species.S) (x Species.I) (x Species.E)
        (x Species.ES) (x Species.ESI) ∧
    (mixedNetwork.massActionField (mixedRates k₁ kb k₂ k₃ kb₃ k₄ kb₄) x) Species.EI =
      eiComplexRate k₃ kb₃ (x Species.I) (x Species.E) (x Species.EI) ∧
    (mixedNetwork.massActionField (mixedRates k₁ kb k₂ k₃ kb₃ k₄ kb₄) x) Species.ESI =
      esiComplexRate k₄ kb₄ (x Species.I) (x Species.ES) (x Species.ESI) ∧
    (mixedNetwork.massActionField (mixedRates k₁ kb k₂ k₃ kb₃ k₄ kb₄) x) Species.P =
      k₂ * x Species.ES ∧
    ¬ mixedNetwork.Reacts cxEIplusS cxESI ∧
    ¬ mixedNetwork.Reacts cxESI cxEIplusS ∧
    (∀ r, mixedNetwork.src r = cxESI → mixedNetwork.prod r Species.P = 0) ∧
    (∀ r, mixedNetwork.src r = cxEI → mixedNetwork.prod r Species.P = 0) ∧
    michaelisConstant k₁ kb k₂ = (kb + k₂) / k₁ ∧
    dissocEI k₃ kb₃ = kb₃ / k₃ ∧
    dissocESI k₄ kb₄ = kb₄ / k₄
    := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [ReactionNetwork.massActionField, mixedNetwork_src, mixedNetwork_prod,
      mixedRates, sum_univ_reaction, prod_univ_species, mixedSrc, mixedProd,
      substrateRate]
    simp
    ring
  · simp only [ReactionNetwork.massActionField, mixedNetwork_src, mixedNetwork_prod,
      mixedRates, sum_univ_reaction, prod_univ_species, mixedSrc, mixedProd,
      inhibitorRate]
    simp
    ring
  · simp only [ReactionNetwork.massActionField, mixedNetwork_src, mixedNetwork_prod,
      mixedRates, sum_univ_reaction, prod_univ_species, mixedSrc, mixedProd,
      enzymeRate, esComplexRate, eiComplexRate, esiComplexRate]
    simp
    ring
  · simp only [ReactionNetwork.massActionField, mixedNetwork_src, mixedNetwork_prod,
      mixedRates, sum_univ_reaction, prod_univ_species, mixedSrc, mixedProd,
      esComplexRate]
    simp
    ring
  · simp only [ReactionNetwork.massActionField, mixedNetwork_src, mixedNetwork_prod,
      mixedRates, sum_univ_reaction, prod_univ_species, mixedSrc, mixedProd,
      eiComplexRate]
    simp
    ring
  · simp only [ReactionNetwork.massActionField, mixedNetwork_src, mixedNetwork_prod,
      mixedRates, sum_univ_reaction, prod_univ_species, mixedSrc, mixedProd,
      esiComplexRate]
    simp
    ring
  · simp only [ReactionNetwork.massActionField, mixedNetwork_src, mixedNetwork_prod,
      mixedRates, sum_univ_reaction, prod_univ_species, mixedSrc, mixedProd]
    simp
  · intro h
    simp only [ReactionNetwork.Reacts, mixedNetwork_src, mixedNetwork_prod] at h
    obtain ⟨r, hsrc, -⟩ := h
    cases r
    · exact absurd (congrFun hsrc Species.E) (by simp [mixedSrc, cxEIplusS])
    · exact absurd (congrFun hsrc Species.ES) (by simp [mixedSrc, cxEIplusS])
    · exact absurd (congrFun hsrc Species.ES) (by simp [mixedSrc, cxEIplusS])
    · exact absurd (congrFun hsrc Species.E) (by simp [mixedSrc, cxEIplusS])
    · exact absurd (congrFun hsrc Species.S) (by simp [mixedSrc, cxEIplusS])
    · exact absurd (congrFun hsrc Species.ES) (by simp [mixedSrc, cxEIplusS])
    · exact absurd (congrFun hsrc Species.ESI) (by simp [mixedSrc, cxEIplusS])
  · intro h
    simp only [ReactionNetwork.Reacts, mixedNetwork_src, mixedNetwork_prod] at h
    obtain ⟨r, hsrc, hprod⟩ := h
    cases r
    · exact absurd (congrFun hsrc Species.E) (by simp [mixedSrc, cxESI])
    · exact absurd (congrFun hsrc Species.ES) (by simp [mixedSrc, cxESI])
    · exact absurd (congrFun hsrc Species.ES) (by simp [mixedSrc, cxESI])
    · exact absurd (congrFun hsrc Species.E) (by simp [mixedSrc, cxESI])
    · exact absurd (congrFun hsrc Species.EI) (by simp [mixedSrc, cxESI])
    · exact absurd (congrFun hsrc Species.ES) (by simp [mixedSrc, cxESI])
    · exact absurd (congrFun hprod Species.ES) (by simp [mixedProd, cxEIplusS])
  · intro r hr
    simp only [mixedNetwork_src] at hr
    cases r
    · exact absurd (congrFun hr Species.E) (by simp [mixedSrc, cxESI])
    · exact absurd (congrFun hr Species.ES) (by simp [mixedSrc, cxESI])
    · exact absurd (congrFun hr Species.ES) (by simp [mixedSrc, cxESI])
    · exact absurd (congrFun hr Species.E) (by simp [mixedSrc, cxESI])
    · exact absurd (congrFun hr Species.EI) (by simp [mixedSrc, cxESI])
    · exact absurd (congrFun hr Species.ES) (by simp [mixedSrc, cxESI])
    · simp [mixedNetwork_prod, mixedProd]
  · intro r hr
    simp only [mixedNetwork_src] at hr
    cases r
    · exact absurd (congrFun hr Species.E) (by simp [mixedSrc, cxEI])
    · exact absurd (congrFun hr Species.ES) (by simp [mixedSrc, cxEI])
    · exact absurd (congrFun hr Species.ES) (by simp [mixedSrc, cxEI])
    · exact absurd (congrFun hr Species.E) (by simp [mixedSrc, cxEI])
    · simp [mixedNetwork_prod, mixedProd]
    · exact absurd (congrFun hr Species.ES) (by simp [mixedSrc, cxEI])
    · exact absurd (congrFun hr Species.ESI) (by simp [mixedSrc, cxEI])
  · rfl
  · rfl
  · rfl

end WantedExt.Biology.MixedInhibitionWanted
