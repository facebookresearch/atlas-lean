/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Gottschalk surjunctivity conjecture
-/
module

public import Mathlib.Topology.Constructions
public import Batteries.Util.ProofWanted

@[expose] public section

namespace MathlibExt.Algebra.GottschalkSurjunctivityWanted

/-! Source record `UM-00001115-Q001`. -/
-- Shift action of G on configurations A^G : (g • x)(h) = x(g⁻¹ * h)
/-- The left shift action of `g : G` on a configuration `x : G → A`, given by
`shiftMap G g x h = x (g⁻¹ * h)`. -/
def shiftMap (G : Type) [Group G] {A : Type} (g : G) (x : G → A) : G → A :=
  fun h => x (g⁻¹ * h)

-- Surjunctivity question: every continuous equivariant injective self-map of A^G is surjective,
-- quantified over all groups G and all finite alphabets A.
-- Continuity is with respect to the prodiscrete (product of discrete) topology on A^G,
-- i.e. Pi.topologicalSpace coming from the discrete topology on A.
-- Equivariance is with respect to the shift action defined above.
/-- The surjunctivity statement as encoded: for every group `G : Type` and every finite type `A`
with the discrete topology, every self-map of `G → A` that is continuous for the product
topology, commutes with `shiftMap`, and is injective is also surjective. -/
def conjecture : Prop :=
  ∀ (G : Type) [Group G] (A : Type) [Fintype A] [TopologicalSpace A] [DiscreteTopology A]
    (φ : (G → A) → (G → A)),
    @Continuous (G → A) (G → A)
      (Pi.topologicalSpace : TopologicalSpace (G → A))
      (Pi.topologicalSpace : TopologicalSpace (G → A)) φ →
    (∀ (g : G) (x : G → A), φ (shiftMap G g x) = shiftMap G g (φ x)) →
    Function.Injective φ → Function.Surjective φ

-- Carried source audit `UM-00001115-Q001` (see the Moved/ record).

/--
Claimed not to hold (unrefereed): Injective, non-surjective cellular automaton over a finite alphabet (K finite
field, alphabet K) from the direct-finiteness counterexample; G is not surjunctive. Alphabet is
finite as the target requires. This records only the registered targets as reported, unrefereed.
Retained companion definitions are not promoted to proved or wanted assertions; no external
proof was replayed or imported by this migration. Source: Nidhal Mghirbi and Seth Douglas,
Kaplansky's conjectures fail for torsion-free hyperbolic groups in positive characteristic
(2026), https://arxiv.org/abs/2611.04599. Moved from
`OpenConjectures/Algebra/GottschalkSurjunctivity`.
-/
public theorem_wanted conjecture_refuted : ¬ conjecture

end MathlibExt.Algebra.GottschalkSurjunctivityWanted
