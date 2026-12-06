/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Algebra.Module.ZLattice.FirstAndLastMinimum

/-!
# Approximate lattice problems GapSVP and SIVP

Place: ComputerScience/cryptography/public-key/isogeny-and-lattice-foundations/
worst-case-to-average-case-lattice-reductions
-/

@[expose] public section

namespace Cslib.Crypto.Lattice

/-- The yes and no input sets of GapSVP and the acceptable-output relation of SIVP.
Each lattice input is a real basis whose integer span is the lattice. -/
structure ApproximateLatticeProblems (n : ℕ) where
  gapSVPYes : Set (Module.Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) × ℝ)
  gapSVPNo : Set (Module.Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) × ℝ)
  sivpOutput : Module.Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) →
    Set (Fin n → EuclideanSpace ℝ (Fin n))

/-- GapSVP requires a decision only on the union of its yes and no input sets. -/
def ApproximateLatticeProblems.gapSVPPromise {n : ℕ} (P : ApproximateLatticeProblems n) :
    Set (Module.Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) × ℝ) :=
  P.gapSVPYes ∪ P.gapSVPNo

/-- **Approximate lattice problems GapSVP and SIVP.** For a dimension-dependent factor
`γ` with `γ n ≥ 1`, specify the two problems on the full-rank Euclidean lattice
`L = Submodule.span ℤ (Set.range b)` given by a real basis `b`.

GapSVP's yes inputs satisfy `ZLattice.firstMinimum L ≤ d`; its no inputs satisfy
`γ n * d < ZLattice.firstMinimum L`. Its promise is `gapSVPPromise`, the union of these
sets, so the intermediate region is outside the promise. The threshold `d` ranges over
`ℝ`, as in the page's statement.

SIVP's acceptable outputs are exactly the families of `n` lattice vectors linearly
independent over `ℝ`, each of norm at most `γ n * ZLattice.lastMinimum L`.
They need not be integer bases of `L`. Positive dimension is required for the page's
shortest nonzero-vector description: the imported minima use infima, and in dimension
zero the first minimum is zero with no nonzero vector attaining it.

Source: O. Regev, *On Lattices, Learning with Errors, Random Linear Codes, and Cryptography*,
JACM 56 (2009), article 34; STOC (2005). C. Peikert, *Public-Key Cryptosystems from the
Worst-Case Shortest Vector Problem*, STOC (2009). The ATLAS page's beliefs about hardness
for polynomial factors, including quantum algorithms, and its LWE motivation are
background rather than additional complexity or reduction assertions. -/
def_wanted gapSVPAndSIVP (γ : ℕ → ℝ) (hγ : ∀ n, 1 ≤ γ n) :
    ∀ (n : ℕ) (_hn : 0 < n), {P : ApproximateLatticeProblems n //
      ∀ b : Module.Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)),
        (∀ d : ℝ, (b, d) ∈ P.gapSVPYes ↔
          ZLattice.firstMinimum (Submodule.span ℤ (Set.range b)) ≤ d) ∧
        (∀ d : ℝ, (b, d) ∈ P.gapSVPNo ↔
          γ n * d < ZLattice.firstMinimum (Submodule.span ℤ (Set.range b))) ∧
        (∀ ω : Fin n → EuclideanSpace ℝ (Fin n), ω ∈ P.sivpOutput b ↔
          LinearIndependent ℝ ω ∧ ∀ i,
            ω i ∈ Submodule.span ℤ (Set.range b) ∧
              ‖ω i‖ ≤ γ n * ZLattice.lastMinimum (Submodule.span ℤ (Set.range b)))}

end Cslib.Crypto.Lattice

end
