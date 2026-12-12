/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Phylogenetics.QuarnetSupportOrdering

/-! # Consistency of quarnet puzzling

The consistency statement includes the complete contraction to the star and uses
exact travelling-salesman tours. It concerns noiseless, unweighted quarnets, not
statistical consistency of the upstream alignment-to-quarnet methods.

Source: Holtgrefe et al., <https://doi.org/10.1093/molbev/msaf067>, Theorem 1
and open UEA author manuscript,
<https://ueaeprints.uea.ac.uk/id/eprint/98904/1/Squirrel_manuscript_biorxiv2.pdf>, Appendix A.
-/

@[expose] public section

namespace WantedExt.Biology.QuarnetPuzzlingWanted

open Domains.Biology.Phylogenetics.QuarnetPuzzling
open Cslib.Algorithms.Lean.MetricTSP (IsMetricCost)
open WantedExt.Biology.ComputationalBiology.PhylogeneticTreeSpaceWanted (IsThick)

/-- Four-leaf restriction gives exactly one valid shape on the specified four-set.

Source: Holtgrefe et al., <https://doi.org/10.1093/molbev/msaf067>, “Quarnets,” Fig. 9d
and the restriction definition following Eq. (3). -/
theorem_wanted existsUnique_induced_shape {n : ℕ} (N : Network n) (L : FourSet (Taxon n)) :
    ∃! q, N.Induces L q ∧ q.ValidOn L.val

/-- On a profile induced by a network, the Berry–Gascuel consensus is the network's
blobtree. This uses all agreeing quartets for each edge, not merely the absence of
an observed contradiction.

Source: Holtgrefe et al., <https://doi.org/10.1093/molbev/msaf067>, Step A1;
open UEA author manuscript,
<https://ueaeprints.uea.ac.uk/id/eprint/98904/1/Squirrel_manuscript_biorxiv2.pdf>, Lemma A.2. -/
theorem_wanted consensus_is_blobtree {n : ℕ} (N : Network n) (Q : DenseInput (Taxon n))
    (hQ : N.HasProfile Q) (T : BlobTree n) : IsConsensus Q T ↔ T = N.tree

/-- Every thick split has unit support on the unit-weight profile exactly when the
network has that split. Every other thick split has strictly lower support.

Derived here from the unanimous-split characterization and the existence of
at least one two-by-two four-set for a thick split.

Source: Holtgrefe et al., <https://doi.org/10.1093/molbev/msaf067>, Eq. (4);
open UEA author manuscript,
<https://ueaeprints.uea.ac.uk/id/eprint/98904/1/Squirrel_manuscript_biorxiv2.pdf>,
Lemma A.2 and proof of Theorem 1. -/
theorem_wanted unit_support_of_induced {n : ℕ} (N : Network n) (Q : DenseInput (Taxon n))
    (hQ : N.HasProfile Q) (A : Finset (Taxon n)) (hA : IsThick n A) :
    (A ∈ N.tree.splits → splitSupport Q.unitWeights A = 1) ∧
    (A ∉ N.tree.splits → splitSupport Q.unitWeights A < 1)

/-- The only decoration on a sunlet is its cycle, on the top cluster of the star.
A presentation starts with the leaf below that cycle's reticulation.

Derived here: the star's branch blocks are singletons, converting label orders
to the decoration representation without changing their incidence.

Source: Holtgrefe et al., <https://doi.org/10.1093/molbev/msaf067>, Step B2;
open UEA author manuscript,
<https://ueaeprints.uea.ac.uk/id/eprint/98904/1/Squirrel_manuscript_biorxiv2.pdf>,
Lemma A.3 and Fig. A.13. -/
def IsSunletOrder {n : ℕ} (N : Network n) (order : List (Taxon n)) : Prop :=
  N.tree = Domains.Biology.Phylogenetics.QuarnetPuzzling.star n ∧
    order.Nodup ∧ order.toFinset = Finset.univ ∧
    ∃ r : Taxon n, order.head? = some r ∧ N.decoration (Finset.univ.erase 0) =
      some ⟨cyclicPairs (order.map (fun x => {x})), {r}⟩

/-- The representative distance for a sunlet profile is a metric. In the cycle's
one-based order starting at the reticulation leaf, each value equals half the
polynomial of Lemma A.3. The indices here start at zero and are shifted by one.

Source: Holtgrefe et al., <https://doi.org/10.1093/molbev/msaf067>, Eq. (5);
open UEA author manuscript,
<https://ueaeprints.uea.ac.uk/id/eprint/98904/1/Squirrel_manuscript_biorxiv2.pdf>, Lemma A.3. -/
theorem_wanted sunlet_distance_formula {n : ℕ} (hn : 3 ≤ n) (N : Network n)
    (Q : DenseInput (Taxon n)) (hQ : N.HasProfile Q) (order : List (Taxon n))
    (horder : IsSunletOrder N order) :
    IsMetricCost (representativeDistance Q.unitWeights) ∧
    (∀ a b, representativeDistance Q.unitWeights a b = 0 ↔ a = b) ∧
    ∀ i j : Fin order.length, i < j →
      2 * representativeDistance Q.unitWeights (order.get i) (order.get j) =
        twiceSunletDistance (n + 1 : ℕ) (i.val + 1 : ℕ) (j.val + 1 : ℕ)

/-- The optimal tours of a sunlet distance are precisely the original circular
order up to change of starting point and direction.

Source: Holtgrefe et al., <https://doi.org/10.1093/molbev/msaf067>, Step B2;
open UEA author manuscript,
<https://ueaeprints.uea.ac.uk/id/eprint/98904/1/Squirrel_manuscript_biorxiv2.pdf>, Lemma A.5. -/
theorem_wanted sunlet_exact_tours {n : ℕ} (hn : 3 ≤ n) (N : Network n)
    (Q : DenseInput (Taxon n)) (hQ : N.HasProfile Q) (order : List (Taxon n))
    (horder : IsSunletOrder N order) (tour : List (Taxon n)) :
    IsExactTour Q.unitWeights tour ↔
      tour.Nodup ∧ tour.toFinset = Finset.univ ∧ cyclicPairs tour = cyclicPairs order

/-- For the true blobtree, exact cycle expansion recovers the original network.
This includes the four-block marking rule and rootability fallback.

Source: Holtgrefe et al., <https://doi.org/10.1093/molbev/msaf067>, Algorithm 3;
open UEA author manuscript,
<https://ueaeprints.uea.ac.uk/id/eprint/98904/1/Squirrel_manuscript_biorxiv2.pdf>,
Appendix A (proof of Theorem 1). -/
theorem_wanted expand_true_blobtree {n : ℕ} (hn : 3 ≤ n) (N : Network n)
    (Q : DenseInput (Taxon n)) (hQ : N.HasProfile Q) (M : Network n) :
    IsExpansion Q.unitWeights N.tree M ↔ M = N

/-- Two triangle-free level-1 networks with the same dense induced quarnet profile
are equal in the label-preserving branch representation.

Source: Holtgrefe et al., <https://doi.org/10.1093/molbev/msaf067>, Theorem 1;
open UEA author manuscript,
<https://ueaeprints.uea.ac.uk/id/eprint/98904/1/Squirrel_manuscript_biorxiv2.pdf>,
proof of Theorem 1 (citing Frohn et al.). -/
theorem_wanted tf_profile_determines_network {n : ℕ} (hn : 3 ≤ n)
    (N M : Network n) (Q : DenseInput (Taxon n)) (hN : N.HasProfile Q) (hM : M.HasProfile Q) : N = M

/-- On the unit-weight induced profile, at least one complete run of the corrected
candidate sequence with exact tours returns the generating network, and every
completed run returns that same network. This does not assert a completion for
every possible choice of refinement or tie sequence.

Derived here: the roadmap's all-prefix sequence includes the star, which the
candidate range printed in Algorithm 2 omits.

Source: Holtgrefe et al., <https://doi.org/10.1093/molbev/msaf067>, Theorem 1 and
Algorithm 2; open UEA author manuscript,
<https://ueaeprints.uea.ac.uk/id/eprint/98904/1/Squirrel_manuscript_biorxiv2.pdf>, Appendix A. -/
theorem_wanted squirrel_combinatorial_consistency {n : ℕ} (hn : 3 ≤ n)
    (N : Network n) (Q : DenseInput (Taxon n)) (hQ : N.HasProfile Q) :
    ∀ M : Network n, IsSquirrelResult Q.unitWeights M ↔ M = N

end WantedExt.Biology.QuarnetPuzzlingWanted
