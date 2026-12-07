/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import PhyslibExt.Chemistry.SolutionComposition
public import PhyslibExt.Chemistry.Thermodynamics.FundamentalRelation

namespace WantedExt.Chemistry

open scoped BigOperators
open Chemistry.Thermodynamics

/-- The transformed Gibbs energy at fixed temperature, pressure, ionic strength, pH and pMg
is the partial Legendre transform subtracting the total hydrogen and magnesium atom amounts
multiplied by their fixed free-ion molar chemical potentials. The corresponding species
potentials subtract the same reservoirs weighted by the species' atom counts. The assumed Euler
relation gives both the ordinary and transformed energy sums; matching free-ion potentials vanish
after transformation.

The finite species family is `Fin k`; natural atom counts encode nonnegative integers. The
fundamental relation and its domain provide the equilibrium, differentiability and homogeneity
assumptions (and positive internal energy and volume). Its particle coordinates and chemical
potentials are related to molar quantities by the positive Avogadro constant `N_A`. Numerical
amounts are in moles, volume is in litres, and standard concentration is `1 mol/L`. pH and pMg
use dimensionless concentrations from `Chemistry.SolutionComposition.molarity`, not activities.
The standard formation energies are evaluated at the fixed `T` and `I`; hydrogen's zero-ionic-
strength convention imposes no zero value at positive ionic strength.

With `magnesium = some mg`, both reservoir terms are subtracted, following the 1994 sign
convention. With `magnesium = none`, the magnesium terms and its specified-concentration and
matching-potential conditions disappear, giving the pH-only variant on any finite species family
containing hydrogen. If magnesium species are absent, that family excludes them; no species
retained in it has zero amount. Further reservoirs, such as water or coenzymes, are outside this
statement.

Sources: R. A. Alberty et al., *Recommendations for terminology and databases for biochemical
thermodynamics*, Biophysical Chemistry 155 (2011), 89–103,
https://doi.org/10.1016/j.bpc.2011.03.007; author manuscript, Sections 3, 5 and 7,
equations (3-1)–(3-4), (5-1), (5-3) and (7-12). R. A. Alberty et al., *Recommendations for
nomenclature and tables in biochemical thermodynamics* (Recommendations 1994), Pure Appl. Chem.
66 (1994), 1641–1666; IUBMB web version, Section 5, equations (46)–(48) and Section 5.3,
https://iubmb.qmul.ac.uk/thermod/noGreek/th5.html. -/
public theorem_wanted transformedGibbsEnergy
    (k : ℕ) (F : FundamentalRelation k) (x : ThermoState k)
    (hx : x ∈ thermoDomain k) (T P I R N_A : ℝ)
    (hT : T = temp F.S x) (hT_pos : 0 < T) (hP : P = press F.S x)
    (hR : 0 < R) (hN_A : 0 < N_A)
    (n μ : Fin k → ℝ) (hn : ∀ j, 0 < n j)
    (hN : ∀ j, x.2.2 j = N_A * n j)
    (hμ : ∀ j, chemPot F.S x j = μ j / N_A)
    (hEuler : x.1 = T * F.S x - P * x.2.1 + ∑ j, μ j * n j)
    (hydrogen : Fin k) (magnesium : Option (Fin k)) (N_H N_Mg : Fin k → ℕ)
    (hH : N_H hydrogen = 1 ∧ N_Mg hydrogen = 0)
    (hMg : ∀ mg, magnesium = some mg → N_H mg = 0 ∧ N_Mg mg = 1)
    (ΔfGH ΔfGMg pH pMg : ℝ) (hH_standard : I = 0 → ΔfGH = 0)
    (hpH : pH = -Real.logb 10 (Chemistry.SolutionComposition.molarity (n hydrogen) x.2.1 / 1))
    (hpMg : ∀ mg, magnesium = some mg →
      pMg = -Real.logb 10 (Chemistry.SolutionComposition.molarity (n mg) x.2.1 / 1)) :
    let nH : ℝ := ∑ j, (N_H j : ℝ) * n j
    let nMg : ℝ := ∑ j, (N_Mg j : ℝ) * n j
    let μH : ℝ := ΔfGH - R * T * Real.log 10 * pH
    let μMg : ℝ := ΔfGMg - R * T * Real.log 10 * pMg
    let G : ℝ := x.1 - T * F.S x + P * x.2.1
    let G' : ℝ := G - nH * μH - (match magnesium with
      | none => 0
      | some _ => nMg * μMg)
    let μ' : Fin k → ℝ := fun j => μ j - (N_H j : ℝ) * μH - (match magnesium with
      | none => 0
      | some _ => (N_Mg j : ℝ) * μMg)
    G = ∑ j, μ j * n j ∧
    G' = ∑ j, μ' j * n j ∧
    (μ hydrogen = μH → (∀ mg, magnesium = some mg → μ mg = μMg) →
      μ' hydrogen = 0 ∧ ∀ mg, magnesium = some mg → μ' mg = 0)

end WantedExt.Chemistry
