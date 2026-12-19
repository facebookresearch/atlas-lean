/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Combinatorics.SimpleGraph.Dart
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Tilted
public import MathlibExt.Combinatorics.SimpleGraph.Lattice.HypercubicLattice

open MeasureTheory Real StatMech.Lattice

namespace WantedExt.StatisticalMechanics

open Classical in
/-- **Disordered XY model and Nishimori average.** For $d ≥ 1$ and a finite set $Λ$ in
$ℤ^d$, use both orientations of every nearest-neighbour bond in $Λ$. The dimension bound
`_hd` restricts the model's domain but is not needed to form the lattice graph. Disorder
assigns real values to these darts, negating the value on reversal. For $u > 0$ its probability law
projects on each dart to Lebesgue measure on $[-π,π)$ tilted by $u\cos w$: the density
is $e^{u\cos w}$ divided by its integral over that interval. For every choice of one dart
per bond, the joint law of the selected values is the product of those marginals.
The disorder expectation integrates against the disorder law.

For fixed disorder $ω$ and $β > 0$, the free-boundary spin law on $[0,2π)^Λ$ is the
probability measure obtained by weighting product Lebesgue measure by
$\exp((β/2)\sum_{(i,j)}\cos(θ_i-θ_j+ω_{i,j}))$ and dividing by the partition function,
the integral of that weight. The sum runs over darts. On the Nishimori line the average of
a real spin observable integrates its spin expectation against the disorder law at $u=β$.
Integrals use Lean's zero convention for nonintegrable functions.

Source: [C. Garban and T. Spencer, *Continuous symmetry breaking along the Nishimori line*
(§1.2.1, Definitions 1.1–1.2, (1.3)–(1.5) and footnote 1, p. 3; §1.2.3, Theorem 1.3,
p. 4; §2, Lemma 2.1 and proof at (2.1), pp. 7–8)][garbanSpencer2023nishimoriV3]. The
finite sets are as in Theorem 1.3; the product interpretation follows the disorder average
in Lemma 2.1 rather than just the pairwise independence in Definition 1.1. -/
public def_wanted disorderedXYNishimori (d : ℕ) (_hd : 1 ≤ d) (Λ : Finset (Site d)) :
    let G := (hypercubicLattice d).induce (Λ : Set (Site d))
    let Ω := {ω : G.Dart → ℝ // ∀ e, ω e.symm = -ω e}
    let Angle := Set.Ico (0 : ℝ) (2 * π)
    let Spin := Λ → Angle
    let base := Measure.pi fun _ : Λ => Measure.comap (Subtype.val : Angle → ℝ) volume
    let bond := fun u : Set.Ioi (0 : ℝ) =>
      (volume.restrict (Set.Ico (-π) π)).tilted fun w => u.val * cos w
    let logWeight := fun (β : Set.Ioi (0 : ℝ)) (ω : Ω) (θ : Spin) =>
      β.val / 2 * ∑ e : G.Dart, cos ((θ e.fst).val - (θ e.snd).val + ω.val e)
    Σ disorder : Set.Ioi (0 : ℝ) → Measure Ω,
    Σ expectation : Set.Ioi (0 : ℝ) → (Ω → ℝ) → ℝ,
    Σ Z : Set.Ioi (0 : ℝ) → Ω → ℝ,
    Σ gibbs : Set.Ioi (0 : ℝ) → Ω → Measure Spin,
    { average : Set.Ioi (0 : ℝ) → (Spin → ℝ) → ℝ //
      (∀ u, IsProbabilityMeasure (disorder u) ∧
        (∀ e : G.Dart, (disorder u).map (fun ω => ω.val e) = bond u) ∧
        (∀ s : G.edgeSet → G.Dart, (∀ b, (s b).edge = b.val) →
          (disorder u).map (fun ω b => ω.val (s b)) = Measure.pi fun _ => bond u) ∧
        (∀ f, expectation u f = ∫ ω, f ω ∂disorder u)) ∧
      (∀ β ω, Z β ω = ∫ θ, exp (logWeight β ω θ) ∂base ∧
        IsProbabilityMeasure (gibbs β ω) ∧ gibbs β ω = base.tilted (logWeight β ω)) ∧
      (∀ β F, average β F = expectation β fun ω => ∫ θ, F θ ∂gibbs β ω) }

end WantedExt.StatisticalMechanics
