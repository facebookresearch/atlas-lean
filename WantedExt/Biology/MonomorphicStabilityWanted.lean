/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.Classical.Dioecy
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.Logic.Function.Iterate

/-! # Stability of monomorphic states under differential viability selection in the two sexes -/

@[expose] public section

namespace WantedExt.Biology.MonomorphicStabilityWanted

open Filter Topology
open scoped BigOperators ENNReal
open MathlibExt.Biology.PopulationGenetics.HardyWeinberg (transmit)
open MathlibExt.Biology.PopulationGenetics.Classical.Dioecy (bind_map_prodMk_apply)

/-- Euclidean coordinates, female allele frequency first and male frequency second. -/
abbrev State := EuclideanSpace ℝ (Fin 2)

def square : Set State := {x | ∀ i, x i ∈ Set.Icc 0 1}

def state (pf pm : ℝ) : State := WithLp.toLp 2 ![pf, pm]

/-- Viabilities of `A₁A₁`, either ordering of `A₁A₂`, and `A₂A₂`; `true` denotes `A₁`. -/
def genotypeViability (w1 w2 w3 : ℝ) (g : Bool × Bool) : ℝ :=
  if g.1 then (if g.2 then w1 else w2) else (if g.2 then w2 else w3)

/-- Real mass of an ordered zygote formed from independent female and male gametes. -/
noncomputable def zygoteMass (pf pm : PMF Bool) (g : Bool × Bool) : ℝ :=
  ((pf.bind fun a => pm.map (Prod.mk a)) g).toReal

/-- Independent gamete laws multiply to give each real ordered-genotype frequency. -/
theorem zygoteMass_eq (pf pm : PMF Bool) (g : Bool × Bool) :
    zygoteMass pf pm g = (pf g.1).toReal * (pm g.2).toReal := by
  rw [zygoteMass, bind_map_prodMk_apply pf pm g.1 g.2, ENNReal.toReal_mul]

/-- Viability-weighted frequency of `A₁` among survivors, using Mendelian transmission. -/
noncomputable def selectedFrequency (w1 w2 w3 : ℝ) (pf pm : PMF Bool) : ℝ :=
  (∑ g : Bool × Bool,
    genotypeViability w1 w2 w3 g * zygoteMass pf pm g * (transmit g true).toReal) /
  (∑ g : Bool × Bool, genotypeViability w1 w2 w3 g * zygoteMass pf pm g)

def meanFitness (w1 w2 w3 : ℝ) (x : State) : ℝ :=
  w1 * x 1 * x 0 + w2 * (x 1 * (1 - x 0) + x 0 * (1 - x 1)) +
    w3 * (1 - x 1) * (1 - x 0)

noncomputable def alleleStep (w1 w2 w3 : ℝ) (x : State) : ℝ :=
  (2 * w1 * x 1 * x 0 + w2 * (x 1 * (1 - x 0) + x 0 * (1 - x 1))) /
    (2 * meanFitness w1 w2 w3 x)

noncomputable def selectionMap (wf1 wf2 wf3 wm1 wm2 wm3 : ℝ) (x : State) : State :=
  state (alleleStep wf1 wf2 wf3 x) (alleleStep wm1 wm2 wm3 x)

/-- Stability and attraction relative to the square, including the zeroth iterate. -/
def LocallyAsymptoticallyStable (T : State → State) (z : State) : Prop :=
  z ∈ square ∧ T z = z ∧
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ x ∈ square, dist x z < δ →
        (∀ n : ℕ, dist (T^[n] x) z < ε) ∧
          Tendsto (fun n : ℕ => T^[n] x) atTop (𝓝 z)

/-- Arbitrarily close initial states in the square can escape one fixed Euclidean radius. -/
def Unstable (T : State → State) (z : State) : Prop :=
  z ∈ square ∧ T z = z ∧
    ∃ ε : ℝ, 0 < ε ∧ ∀ δ : ℝ, 0 < δ →
      ∃ x ∈ square, dist x z < δ ∧ ∃ n : ℕ, ε < dist (T^[n] x) z

/-- The matrix of the actual Fréchet derivative in the ordered Euclidean coordinates. -/
noncomputable def jacobian (T : State → State) (z : State) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j => (fderiv ℝ T z) (EuclideanSpace.single j 1) i

/-- Stability of the two monomorphic states under differential viability selection in the
two sexes at one autosomal biallelic locus, with discrete generations, normal Mendelian
segregation and random mating among selected adults. Independent female and male gametes
give the three stated zygote frequencies; viability-weighting and Mendelian transmission
give `selectionMap` in coordinates `(p_f, p_m)`. The map preserves the square and fixes
`(0, 0)` and `(1, 1)`. At either endpoint its Jacobian has spectrum `{0, λ}`, with `λ > 0`,
so `λ` is the dominant eigenvalue. Each endpoint is locally asymptotically stable when its
dominant eigenvalue is less than one and unstable when it is greater than one. No claim is
made at equality. All six viabilities are strictly positive, as assumed by the planned
statement; this positivity condition is not explicit in the cited source.

Source: J. F. Kidwell, M. T. Clegg, F. M. Stewart and T. Prout, "Regions of stable equilibria
for models of differential selection in the two sexes under random mating", Genetics 85
(1977), 171–183, pp. 172–173 (model and recursions), p. 177 (Jacobian and eigenvalues),
p. 178 (monomorphic stability), https://doi.org/10.1093/genetics/85.1.171. -/
public theorem_wanted monomorphic_stability
    (wf1 wf2 wf3 wm1 wm2 wm3 : ℝ)
    (hf1 : 0 < wf1) (hf2 : 0 < wf2) (hf3 : 0 < wf3)
    (hm1 : 0 < wm1) (hm2 : 0 < wm2) (hm3 : 0 < wm3) :
    let T := selectionMap wf1 wf2 wf3 wm1 wm2 wm3
    let z0 : State := 0
    let z1 := state 1 1
    let lambda0 := wf2 / (2 * wf3) + wm2 / (2 * wm3)
    let lambda1 := wf2 / (2 * wf1) + wm2 / (2 * wm1)
    (∀ pf pm : PMF Bool,
      let x := state (pf true).toReal (pm true).toReal
      zygoteMass pf pm (true, true) = x 1 * x 0 ∧
      zygoteMass pf pm (true, false) + zygoteMass pf pm (false, true) =
        x 1 * (1 - x 0) + x 0 * (1 - x 1) ∧
      zygoteMass pf pm (false, false) = (1 - x 1) * (1 - x 0) ∧
      selectedFrequency wf1 wf2 wf3 pf pm = T x 0 ∧
      selectedFrequency wm1 wm2 wm3 pf pm = T x 1) ∧
    (∀ x ∈ square, 0 < meanFitness wf1 wf2 wf3 x ∧
      0 < meanFitness wm1 wm2 wm3 x) ∧
    Set.MapsTo T square square ∧
    T z0 = z0 ∧ T z1 = z1 ∧
    HasFDerivAt T (fderiv ℝ T z0) z0 ∧
    jacobian T z0 =
      ![![wf2 / (2 * wf3), wf2 / (2 * wf3)],
        ![wm2 / (2 * wm3), wm2 / (2 * wm3)]] ∧
    (0 < lambda0 ∧
      spectrum ℂ ((jacobian T z0).map (algebraMap ℝ ℂ)) = {0, (lambda0 : ℂ)}) ∧
    HasFDerivAt T (fderiv ℝ T z1) z1 ∧
    jacobian T z1 =
      ![![wf2 / (2 * wf1), wf2 / (2 * wf1)],
        ![wm2 / (2 * wm1), wm2 / (2 * wm1)]] ∧
    (0 < lambda1 ∧
      spectrum ℂ ((jacobian T z1).map (algebraMap ℝ ℂ)) = {0, (lambda1 : ℂ)}) ∧
    (lambda0 < 1 → LocallyAsymptoticallyStable T z0) ∧
    (1 < lambda0 → Unstable T z0) ∧
    (lambda1 < 1 → LocallyAsymptoticallyStable T z1) ∧
    (1 < lambda1 → Unstable T z1)

end WantedExt.Biology.MonomorphicStabilityWanted
