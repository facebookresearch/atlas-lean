/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Neuroscience.RobustHeteroclinicCycles

/-!
# Persistence of heteroclinic connection schemes

An orbit is specified by its image rather than its speed. In the sufficient direction the
unfolded field must retain the original geometric cycle. This is not the assertion that the
original field already has transverse intersections.
-/

@[expose] public section

namespace NeuralHeteroclinic

open Set

/-- Let a `C¹` field on real `n`-space have a bounded global attractor and preserve a finite
family of nonempty affine spaces containing the whole space and closed under nonempty
intersections. Take a nonempty cyclic sequence of hyperbolic equilibria and nonconstant
connecting orbits. Use compact-open `C¹` neighborhoods on real `n`-space: the fields and their
first derivatives are uniformly close on a compact test set. Persistence means that for every
`ε > 0` there is such a neighborhood in which every admissible field has a cycle with the same
ordered minimal carriers: corresponding vertices are less than `ε` apart, and corresponding
orbit images are less than `ε` apart in Hausdorff distance. If the cycle persists, then on each
carrier the source unstable and target stable indices sum to at least the carrier dimension plus
one. Conversely, if all these inequalities hold, in every `C¹` neighborhood of the field there
is an admissible field for which the *same geometric cycle* is robust with this scheme. Neither
attraction of the cycle nor robustness of the original field in the converse is asserted.
Sources: P. Ashwin, Ö. Karabacak and T. Nowotny, *Criteria for robustness of heteroclinic cycles
in neural microcircuits* (2011), §2.1, Eqs. (6)–(11), Theorem 1,
<https://doi.org/10.1186/2190-8567-1-13>. -/
theorem_wanted constrainedPersistence {n p : ℕ} (I : AffineConstraints n) (C : CycleData n p)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (hf : I.Admits f)
    (hC : C.IsCycleFor f) :
    (C.Robust I f → C.MeetsIndexBound I f) ∧
      (C.MeetsIndexBound I f → ∀ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K →
        ∀ δ : ℝ, 0 < δ → ∃ g, C1CloseOn K δ f g ∧ C.Robust I g)

/-- A nonempty cycle of hyperbolic equilibria and nonconstant connecting orbits of a `C¹` field
on real `n`-space with a bounded global attractor is not robust among all such fields. The
necessity direction of constrained persistence, applied to the whole-space family, gives an
impossible common-carrier index bound. This reduction includes a one-vertex homoclinic loop.
Sources: P. Ashwin, Ö. Karabacak and T. Nowotny, *Criteria for robustness of heteroclinic cycles
in neural microcircuits* (2011), §2, Eqs. (2)–(3), Proposition 1,
<https://doi.org/10.1186/2190-8567-1-13>. -/
theorem_wanted noUnconstrainedPersistence {n p : ℕ} (C : CycleData n p)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hf : (unconstrained n).Admits f) (hC : C.IsCycleFor f) : ¬ C.Robust (unconstrained n) f := by
  intro hr
  exact C.not_meetsIndexBound_of_common_carrier (unconstrained n) f ⊤
    (fun i ↦ unconstrained_carrier (C.edge i))
    ((❰constrainedPersistence❱ (unconstrained n) C f hf hC).1 hr)

end NeuralHeteroclinic
