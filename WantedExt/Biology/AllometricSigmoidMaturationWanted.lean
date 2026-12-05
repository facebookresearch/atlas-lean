/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Topology.Algebra.Order.Field

/-!
# Allometric size scaling with sigmoid maturation

Pharmacokinetic parameters scaled to body size by an allometric power law, with
metabolic clearance multiplied by a sigmoid maturation function of postmenstrual
age (the Eleveld general-purpose propofol model).
-/

@[expose] public section

namespace WantedExt.Biology.AllometricSigmoidMaturationWanted

open Filter Topology Set

/-- The allometric power law `y = b * x ^ a`: a pharmacokinetic parameter (a clearance
or a compartment volume) scaled to a size descriptor `x` (total body weight, fat-free
mass, or a volume itself) with constant `b` and exponent `a`. The intended domain is
`b > 0` and `x > 0`. -/
noncomputable def allometric (b a x : ℝ) : ℝ := b * x ^ a

/-- The sigmoid maturation function `f_sigmoid(x; E50, λ) = x ^ λ / (x ^ λ + E50 ^ λ)`
for a covariate `x` (postmenstrual age, or postnatal age plus 40 weeks),
half-maturation value `E50` and steepness `λ`. This is the Hill/`Emax` fraction; the
intended domain is `x ≥ 0`, `E50 > 0` and `λ > 0`. -/
noncomputable def sigmoidMaturation (x E50 lam : ℝ) : ℝ :=
  x ^ lam / (x ^ lam + E50 ^ lam)

/-- The age-decline factor `f_aging(κ) = exp (κ * (AGE - AGE_ref))`. -/
noncomputable def agingDecline (κ age ageRef : ℝ) : ℝ :=
  Real.exp (κ * (age - ageRef))

/-- The combined clearance model `CL = θCL * (x / xref) ^ 0.75 *
(f_sigmoid(PMA) / f_sigmoid(PMA_ref)) * g`: allometric size scaling with exponent
`0.75` for clearances, sigmoid maturation in postmenstrual age normalized by its value
at the reference patient, and the combined other-covariate factor `g` (age-decline
factors and comedication effects). -/
noncomputable def clearance (θCL x xref PMA PMAref E50 lam g : ℝ) : ℝ :=
  θCL * (x / xref) ^ (0.75 : ℝ) *
    (sigmoidMaturation PMA E50 lam / sigmoidMaturation PMAref E50 lam) * g

/-- The metabolic-clearance maturation of the general-purpose propofol model in
postmenstrual age: `E50 = 42.3` weeks and `λ = 9.06`. -/
noncomputable def eleveldMaturation (PMA : ℝ) : ℝ :=
  sigmoidMaturation PMA 42.3 9.06

/-- The central-volume maturation of the general-purpose propofol model: the `Emax`
function of weight `f_sigmoid(WGT; 33.6, 1)`. -/
noncomputable def eleveldVolumeFactor (WGT : ℝ) : ℝ :=
  sigmoidMaturation WGT 33.6 1

/-- **Allometric size scaling with sigmoid maturation.** A pharmacokinetic parameter
follows the allometric law `y = b * x ^ a`, which referenced to a standard patient
is `y = yref * (x / xref) ^ a` with `b = yref / xref ^ a > 0`. The sigmoid maturation
function is `0` at `0`, equals `1 / 2` at `E50`, takes values in `[0, 1)` on `x ≥ 0`,
is strictly increasing there, and tends to `1`. At general size `x` and general
postmenstrual age `PMA`, the combined clearance model equals `θCL * (x / xref) ^ 0.75 *
(f_sigmoid(PMA) / f_sigmoid(PMA_ref)) * g`, with a positive maturation denominator at
the reference patient; at the reference patient (`x = xref`, `PMA = PMA_ref`) it equals
`θCL * g`, so with `θCL = yref` and `g = 1` it keeps `y = yref` there. The age-decline
factor is `Real.exp (κ * (age - ageRef))` at general ages, positive, and `1` at the
reference age. In the general-purpose propofol model the metabolic-clearance maturation
is `t ^ 9.06 / (t ^ 9.06 + 42.3 ^ 9.06)` at general `t ≥ 0` and half-maximal at `42.3`
weeks postmenstrual age (with `λ = 9.06`), and the central-volume factor is
`w ^ 1 / (w ^ 1 + 33.6 ^ 1)` at general `w ≥ 0` and half-maximal at weight `33.6`
(with `λ = 1`).

The reference size `xref` and reference parameter `yref` are positive, as a size
descriptor and a clearance or volume; the reference postmenstrual age `PMA_ref` is
positive (the reference patient is mature), which the normalization needs for a
nonzero denominator.

Sources: M. M. Sahinovic, M. M. R. F. Struys and A. R. Absalom, "Clinical
pharmacokinetics and pharmacodynamics of propofol", Clinical Pharmacokinetics 57
(2018), section "Compartmental Modelling" and Table 2 (Eleveld model equations),
https://doi.org/10.1007/s40262-018-0672-3; D. J. Eleveld, P. Colin, A. R. Absalom
and M. M. R. F. Struys, "Pharmacokinetic-pharmacodynamic model for propofol for broad
application in anaesthesia and sedation", British Journal of Anaesthesia 120 (2018). -/
public theorem_wanted allometric_sigmoid_clearance
    (yref xref x a : ℝ) (hyref : 0 < yref) (hx : 0 < x) (href : 0 < xref)
    (E50 lam : ℝ) (hE : 0 < E50) (hlam : 0 < lam)
    (PMA PMAref : ℝ) (hPMA : 0 ≤ PMA) (hPMAref : 0 < PMAref)
    (θCL g : ℝ) :
    (allometric (yref / xref ^ a) a x = yref * (x / xref) ^ a)
    ∧ (0 < yref / xref ^ a)
    ∧ (sigmoidMaturation 0 E50 lam = 0)
    ∧ (sigmoidMaturation E50 E50 lam = 1 / 2)
    ∧ (∀ t : ℝ, 0 ≤ t → sigmoidMaturation t E50 lam ∈ Ico 0 1)
    ∧ StrictMonoOn (fun t => sigmoidMaturation t E50 lam) (Ici 0)
    ∧ Tendsto (fun t => sigmoidMaturation t E50 lam) atTop (𝓝 1)
    ∧ (clearance θCL x xref PMA PMAref E50 lam g = θCL * (x / xref) ^ (0.75 : ℝ) *
        (sigmoidMaturation PMA E50 lam / sigmoidMaturation PMAref E50 lam) * g)
    ∧ (0 < sigmoidMaturation PMAref E50 lam)
    ∧ (clearance θCL xref xref PMAref PMAref E50 lam g = θCL * g)
    ∧ (∀ κ age ageRef : ℝ, agingDecline κ age ageRef = Real.exp (κ * (age - ageRef)))
    ∧ (∀ κ age ageRef : ℝ, 0 < agingDecline κ age ageRef)
    ∧ (∀ κ ageRef : ℝ, agingDecline κ ageRef ageRef = 1)
    ∧ (∀ t : ℝ, 0 ≤ t → eleveldMaturation t =
        t ^ (9.06 : ℝ) / (t ^ (9.06 : ℝ) + (42.3 : ℝ) ^ (9.06 : ℝ)))
    ∧ (eleveldMaturation 42.3 = 1 / 2)
    ∧ (∀ w : ℝ, 0 ≤ w → eleveldVolumeFactor w =
        w ^ (1 : ℝ) / (w ^ (1 : ℝ) + (33.6 : ℝ) ^ (1 : ℝ)))
    ∧ (eleveldVolumeFactor 33.6 = 1 / 2)

end WantedExt.Biology.AllometricSigmoidMaturationWanted
