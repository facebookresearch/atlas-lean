/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.HardyWeinberg
public import Mathlib.Data.Sym.Sym2
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Geometric

/-! # Single-class homozygous-by-descent hidden Markov model -/

@[expose] public section

namespace WantedExt.Biology.SingleClassHBDWanted

open MeasureTheory ProbabilityTheory
open MathlibExt.Biology.PopulationGenetics.HardyWeinberg
open scoped ENNReal BigOperators

/-- The two-state law with mixing coefficient ρ: mass ρ on the HBD state (`true`) and 1 − ρ on
the non-HBD state (`false`); it is the law redrawn after a coancestry change and the stationary
law. -/
noncomputable def stateMass (ρ : unitInterval) (s : Bool) : ℝ :=
  if s then (ρ : ℝ) else 1 - (ρ : ℝ)

/-- Retain the state with probability `exp (-R * d)`; after a coancestry change,
redraw it from `stateMass ρ`. Distances are in Morgans. -/
noncomputable def transition (R : ℝ) (ρ : unitInterval) (d : ℝ) (s t : Bool) : ℝ :=
  Real.exp (-R * d) * (if s = t then 1 else 0) +
    (1 - Real.exp (-R * d)) * stateMass ρ t

/-- HBD duplicates one sampled allele. Non-HBD uses the Hardy–Weinberg offspring
law, then forgets allele order. `gamete_iidGenotype` and `offspring_apply` give
its ordered masses, and the two distinct orders form one heterozygote. -/
noncomputable def emission {A : Type*} (p : PMF A) (s : Bool) : PMF (Sym2 A) :=
  if s then p.map (fun a => Sym2.mk a a)
  else (offspring (iidGenotype p)).map (fun g => Sym2.mk g.1 g.2)

/-- Stationary-initialized hidden-path mass on `n + 1` markers and `n` gaps. -/
noncomputable def pathMass (n : ℕ) (d : ℕ → ℝ) (R : ℝ) (ρ : unitInterval)
    (s : Fin (n + 1) → Bool) : ℝ :=
  stateMass ρ (s 0) * ∏ j : Fin n, transition R ρ (d j) (s j.castSucc) (s j.succ)

/-- Forward weights for observations at markers numbered from zero:
$\alpha_0(t) = \pi(t)\, e_0(t, g_0)$ and
$\alpha_{k+1}(t) = e_{k+1}(t, g_{k+1}) \sum_s \alpha_k(s)\, T_{d_k}(s, t)$, where
$\pi = (\rho, 1 - \rho)$, $T_d$ is the 1R transition matrix for distance $d$ and $e_m$ is the
emission law at marker $m$. -/
noncomputable def forward {A : Type*} (d : ℕ → ℝ) (R : ℝ) (ρ : unitInterval)
    (p : ℕ → PMF A) (g : ℕ → Sym2 A) : ℕ → Bool → ℝ
  | 0, t => stateMass ρ t * (emission (p 0) t (g 0)).toReal
  | k + 1, t => (emission (p (k + 1)) t (g (k + 1))).toReal *
      ∑ s : Bool, forward d R ρ p g k s * transition R ρ (d k) s t

/-- The observed likelihood is the sum of the two final forward weights. -/
noncomputable def likelihood {A : Type*} (n : ℕ) (d : ℕ → ℝ) (R : ℝ)
    (ρ : unitInterval) (p : ℕ → PMF A) (g : ℕ → Sym2 A) : ℝ :=
  ∑ t : Bool, forward d R ρ p g n t

/-- The parameter set {(R, ρ) : R > 0, 0 < ρ < 1} over which the likelihood is maximised
numerically. -/
def fittingDomain : Set (ℝ × unitInterval) :=
  {θ | 0 < θ.1 ∧ 0 < (θ.2 : ℝ) ∧ (θ.2 : ℝ) < 1}

/-- Attained likelihood maximizers, the target of numerical fitting.
This set definition asserts neither attainment nor convergence of an optimizer. -/
noncomputable def likelihoodFits {A : Type*} (n : ℕ) (d : ℕ → ℝ)
    (p : ℕ → PMF A) (g : ℕ → Sym2 A) : Set (ℝ × unitInterval) :=
  {θ | θ ∈ fittingDomain ∧ ∀ η ∈ fittingDomain,
    likelihood n d η.1 η.2 p g ≤ likelihood n d θ.1 θ.2 p g}

/-- Positive number of elementary HBD segments before the first non-HBD redraw.
Mathlib's geometric law counts failures, so it is shifted by one. -/
noncomputable def segmentCount (ρ : unitInterval) : Measure ℕ :=
  Measure.map Nat.succ (geometricMeasure (unitInterval.symm ρ))

/-- A maximal HBD tract is a geometric number of independent exponential
coancestry segments, independent also of the redraws. Lengths are in Morgans;
these are untruncated tracts, before censoring at chromosome boundaries. -/
noncomputable def tractLaw (R : ℝ) (ρ : unitInterval) : Measure ℝ :=
  Measure.sum fun k : ℕ => (geometricMeasure (unitInterval.symm ρ) {k}) •
    Measure.map (fun x : Fin (k + 1) → ℝ => ∑ i, x i)
      (Measure.pi fun _ : Fin (k + 1) => expMeasure R)

/-- **Single-class HBD model (1R).** With rate `R > 0`, HBD mixing coefficient
`0 < ρ < 1`, and nonnegative inter-marker genetic distances, the hidden genome
is a two-state Markov chain with the four transition probabilities below.
No coancestry change has probability `exp (-R * d)`; a change redraws the state
with HBD probability `ρ`. HBD emissions duplicate an allele, while non-HBD
emissions have unordered Hardy–Weinberg masses `pᵢ²` and `2 pᵢ pⱼ`.

The stationary distribution is `(ρ, 1 - ρ)`. Stationary initialization gives
expected HBD proportion `ρ`, here expressed for every normalized nonnegative
choice of marker weights. There are `n + 1` markers, indexed by `Fin (n + 1)`;
alleles form a finite nonempty type and each marker has a normalized law `p`.
Given the hidden states, marker emissions are independent, as expressed by
the product in the observation-law clause.

Under the continuous coancestry renewal interpretation, elementary lengths
are independent exponentials of rate `R`, independently of state redraws.
Their mean is `1 / R`; the number of consecutive HBD segments is positive
geometric with success probability `1 - ρ`. Their sum, an untruncated IBD
tract, is exponential of rate `R * (1 - ρ)` and has mean `1 / (R * (1 - ρ))`.
The forward algorithm equals the observed likelihood obtained by summing over
hidden paths. Numerical fitting maximizes this objective on `fittingDomain`,
as specified by `likelihoodFits`; no optimizer or maximum-existence claim is made.

Source: T. Druet and M. Gautier, "A hidden Markov model to estimate
homozygous-by-descent probabilities associated with nested layers of ancestors",
Theoretical Population Biology (2022), Section 2.1.1, Eqs. (1)–(3),
https://doi.org/10.1016/j.tpb.2022.03.001 (the 1R model of Leutenegger et al.,
American Journal of Human Genetics, 2003). -/
public theorem_wanted singleClassHBD_specification
    (A : Type*) [Fintype A] [Nonempty A] [DecidableEq A]
    (n : ℕ) (d : ℕ → ℝ) (hd : ∀ j : Fin n, 0 ≤ d j)
    (R : ℝ) (hR : 0 < R) (ρ : unitInterval)
    (hρ₀ : 0 < (ρ : ℝ)) (hρ₁ : (ρ : ℝ) < 1) (p : ℕ → PMF A) :
    (∀ x : ℝ, 0 ≤ x →
      transition R ρ x true true = Real.exp (-R * x) +
        (1 - Real.exp (-R * x)) * (ρ : ℝ) ∧
      transition R ρ x false true = (1 - Real.exp (-R * x)) * (ρ : ℝ) ∧
      transition R ρ x false false = Real.exp (-R * x) +
        (1 - Real.exp (-R * x)) * (1 - (ρ : ℝ)) ∧
      transition R ρ x true false =
        (1 - Real.exp (-R * x)) * (1 - (ρ : ℝ)) ∧
      (∀ s t : Bool, 0 ≤ transition R ρ x s t) ∧
      (∀ s : Bool, ∑ t : Bool, transition R ρ x s t = 1) ∧
      (∀ t : Bool, ∑ s : Bool, stateMass ρ s * transition R ρ x s t = stateMass ρ t) ∧
      (expMeasure R (Set.Ioi x)).toReal = Real.exp (-R * x)) ∧
    (∀ m : ℕ, ∀ a b : A,
      (emission (p m) true (Sym2.mk a b)).toReal =
        (if a = b then (p m a).toReal else 0) ∧
      (emission (p m) false (Sym2.mk a b)).toReal =
        (if a = b then (p m a).toReal ^ 2
        else 2 * (p m a).toReal * (p m b).toReal)) ∧
    (∃ Q : PMF (Fin (n + 1) → Bool),
      (∀ s, (Q s).toReal = pathMass n d R ρ s) ∧
      (∀ m : Fin (n + 1), ∀ t : Bool,
        ((Q.map (fun s => s m)) t).toReal = stateMass ρ t) ∧
      (∀ w : Fin (n + 1) → ℝ, (∀ m, 0 ≤ w m) → (∑ m, w m) = 1 →
        (∑ s, (Q s).toReal * ∑ m, w m * (if s m then 1 else 0)) = (ρ : ℝ)) ∧
      (∃ O : PMF (Fin (n + 1) → Sym2 A), ∀ g : ℕ → Sym2 A,
        (O (fun m => g m)).toReal =
          ∑ s, (Q s).toReal * ∏ m : Fin (n + 1),
            (emission (p m) (s m) (g m)).toReal) ∧
      (∀ g : ℕ → Sym2 A,
        likelihood n d R ρ p g =
          ∑ s, (Q s).toReal * ∏ m : Fin (n + 1),
            (emission (p m) (s m) (g m)).toReal)) ∧
    (IsProbabilityMeasure (expMeasure R) ∧
      Integrable (fun x : ℝ => x) (expMeasure R) ∧
      (∫ x : ℝ, x ∂expMeasure R) = 1 / R) ∧
    (IsProbabilityMeasure (segmentCount ρ) ∧ segmentCount ρ {0} = 0 ∧
      ∀ k : ℕ, segmentCount ρ {k + 1} =
        ENNReal.ofReal ((ρ : ℝ) ^ k * (1 - (ρ : ℝ)))) ∧
    (tractLaw R ρ = expMeasure (R * (1 - (ρ : ℝ))) ∧
      IsProbabilityMeasure (tractLaw R ρ) ∧
      Integrable (fun x : ℝ => x) (tractLaw R ρ) ∧
      (∫ x : ℝ, x ∂tractLaw R ρ) = 1 / (R * (1 - (ρ : ℝ))))

end WantedExt.Biology.SingleClassHBDWanted
