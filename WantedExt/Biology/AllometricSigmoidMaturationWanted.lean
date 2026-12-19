/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Dynamics.GoldbeterKoshland
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Monotone.Basic
public import Mathlib.Topology.Basic

/-!
# Allometric size scaling with sigmoid maturation

Pharmacokinetic parameters scaled to body size by an allometric power law, with
metabolic clearance multiplied by a sigmoid maturation function of postmenstrual
age.
-/

@[expose] public section

namespace WantedExt.Biology.AllometricSigmoidMaturationWanted

open Filter
open scoped Topology
open MathlibExt.Biology.Dynamics.GoldbeterKoshland

noncomputable def agingDecline (κ age ageRef : ℝ) : ℝ :=
  Real.exp (κ * (age - ageRef))

/-- **Allometric size scaling with sigmoid maturation.** A pharmacokinetic parameter
`y` (a clearance or a compartment volume) is scaled to a size descriptor `x > 0`
(total body weight, fat-free mass, or a volume itself) by
`y = θ * (x / xref) ^ a * (hill lam E50 S / hill lam E50 Sref) * (agingDecline κ AGE AGEref * c)`,
with `xref > 0`, `E50 > 0`, `lam > 0`, `S ≥ 0` and `Sref > 0`. Sigmoid maturation is
the Hill fraction `hill lam E50 S = S ^ lam / (E50 ^ lam + S ^ lam)`
(reusing `MathlibExt.Biology.Dynamics.GoldbeterKoshland.hill`; the denominator order
differs from the page's `S ^ lam + E50 ^ lam` by commutativity), strictly increasing
on `[0, ∞)`, tending to `1` at infinity, equal to `0` at `S = 0` and to `1 / 2` at
`S = E50`. At the reference covariate (`S = Sref`) the maturation ratio is `1`, so
`y = θ * (x / xref) ^ a * (agingDecline κ AGE AGEref * c)`; with `κ = 0` and `c = 1`
this is the referenced allometric law `y = yref * (x / xref) ^ a` (`θ = yref`, any `a`),
and with `θ = b * xref ^ a` for `b > 0` the unnormalized law `y = b * x ^ a`. A clearance
takes `a = 0.75` with `S` postmenstrual age; the multiplier collects the age-decline factor
`agingDecline κ AGE AGEref = Real.exp (κ * (AGE - AGEref))` and the comedication
multiplier `c`.

Sources: M. M. Sahinovic, M. M. R. F. Struys and A. R. Absalom, "Clinical
pharmacokinetics and pharmacodynamics of propofol", Clinical Pharmacokinetics 57
(2018), section "Compartmental Modelling" and Table 2 (Eleveld model equations),
https://doi.org/10.1007/s40262-018-0672-3; D. J. Eleveld, P. Colin, A. R. Absalom
and M. M. R. F. Struys, "Pharmacokinetic-pharmacodynamic model for propofol for broad
application in anaesthesia and sedation", British Journal of Anaesthesia 120 (2018). -/
public def_wanted scaledParameter
    (θ x xref a S Sref E50 lam κ AGE AGEref c : ℝ)
    (hx : 0 < x) (href : 0 < xref)
    (hE : 0 < E50) (hlam : 0 < lam)
    (hS : 0 ≤ S) (hSref : 0 < Sref) :
    { y : ℝ //
      y = θ * (x / xref) ^ a * (hill lam E50 S / hill lam E50 Sref) *
        (agingDecline κ AGE AGEref * c) ∧
      (S = Sref → y = θ * (x / xref) ^ a * (agingDecline κ AGE AGEref * c)) ∧
      StrictMonoOn (hill lam E50) (Set.Ici 0) ∧
      Tendsto (hill lam E50) atTop (𝓝 1) ∧
      hill lam E50 0 = 0 ∧
      hill lam E50 E50 = 1 / 2 }

end WantedExt.Biology.AllometricSigmoidMaturationWanted
