/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import MathlibExt.Dynamics.PolynomialNetworks.Deficiency

/-!
# Autocatalysis in diluted reaction networks
-/

open Filter Topology MathlibExt.Biology.Dynamics.ComplexBalanced

namespace WantedExt.Biology

open Classical in
/-- **Topological test for autocatalysis.** In a finite network of dynamical species each
reaction consumes one molecule and produces a nonempty multiset not containing its reactant.
Single-product reactions (total multiplicity one) are reversible; all others are forward only.
Draw arrows from the reactant to each product and add the reverse arrows for reversible
reactions. The net-change matrix admits a real flux with strictly positive balance at every
species, strictly positive on forward-only reactions and unrestricted elsewhere, iff every
strongly connected class with no incoming arrow from outside has a reaction consuming in
that class and producing at least two molecules there, counted with multiplicity (Top).

Assume (Top) and a nonempty species set, as needed for a spectral maximum. Fix positive
rates in both directions for reversible reactions and positive rates for forward reactions
except those sending every product outside the reactant's class. For sufficiently small
nonnegative rates of these purely external reactions and of degradation (zero for absence),
the zero-concentration mass-action matrix $M$ has a positive real eigenvalue $L$ maximizing
real part and a nonzero nonnegative eigenvector $v$. No simplicity or growth conclusion is
required in the reducible case. If the graph is strongly connected, $L$ is algebraically
simple, all other eigenvalues have smaller real part, $v$ is strictly positive and for each
nonzero $x ≥ 0$, $e^{-Lt} e^{tM} x$ tends to a positive multiple of $v$ as $t → ∞$.

Source: [J. Unterberger and P. Nghe, *Stoechiometric and dynamical autocatalysis for diluted
chemical reaction networks* (§1, (1), (5)–(8), (10) and the conditions on p. 12; §3,
Theorem 3.1, p. 19; §4, (36)–(39) and (47), pp. 26–28)][unterbergerNghe2022dilutedV2].
The external-rate restriction follows §1.3 and §4B. The source does not prove the precise
normalized limit for every nonzero nonnegative initial vector stated here. -/
public theorem_wanted diluted_autocatalysis_criterion
    {ι ρ : Type*} [Fintype ι] [Fintype ρ] (N : ReactionNetwork ι ρ)
    (hsrc : ∀ r, ∑ i, N.src r i = 1) (hprod : ∀ r, 1 ≤ ∑ i, N.prod r i)
    (hdisjoint : ∀ r i, N.src r i ≠ 0 → N.prod r i = 0) :
    let S : Matrix ι ρ ℝ := Matrix.of fun i r => (N.prod r i : ℝ) - N.src r i
    let rev := fun r => ∑ i, N.prod r i = 1
    let arrow := fun i j => ∃ r, (N.src r i = 1 ∧ 0 < N.prod r j) ∨
      (rev r ∧ N.prod r i = 1 ∧ N.src r j = 1)
    let reach := Relation.ReflTransGen arrow
    let same := fun i j => reach i j ∧ reach j i
    let topCondition := ∀ i, (∀ j, reach j i → reach i j) →
      ∃ r, (∃ j, same i j ∧ N.src r j = 1) ∧
        2 ≤ ∑ j, if same i j then N.prod r j else 0
    let external := fun r => ¬rev r ∧
      ∀ i j, N.src r i = 1 → 0 < N.prod r j → ¬same i j
    ((∃ c : ρ → ℝ, (∀ r, ¬rev r → 0 < c r) ∧ ∀ i, 0 < S.mulVec c i) ↔ topCondition) ∧
    (topCondition → Nonempty ι →
      ∀ k back : ρ → ℝ, (∀ r, ¬external r → 0 < k r) → (∀ r, rev r → 0 < back r) →
      ∃ ε : ℝ, 0 < ε ∧ ∀ (a : ρ → ℝ) (δ : ι → ℝ),
        (∀ r, external r → 0 ≤ a r ∧ a r < ε) → (∀ i, 0 ≤ δ i ∧ δ i < ε) →
        let M : Matrix ι ι ℝ := Matrix.of fun i j =>
          (∑ r, S i r * ((if external r then a r else k r) * N.src r j -
            (if rev r then back r * N.prod r j else 0))) - (if i = j then δ i else 0)
        let spec := spectrum ℂ (M.map Complex.ofReal)
        ∃ (L : ℝ) (v : ι → ℝ), 0 < L ∧ (L : ℂ) ∈ spec ∧ (∀ z ∈ spec, z.re ≤ L) ∧
          0 ≤ v ∧ v ≠ 0 ∧ M.mulVec v = L • v ∧
          ((∀ i j, reach i j) → M.charpoly.rootMultiplicity L = 1 ∧
            (∀ z ∈ spec, z ≠ (L : ℂ) → z.re < L) ∧ (∀ i, 0 < v i) ∧
            ∀ x : ι → ℝ, 0 ≤ x → x ≠ 0 → ∃ κ : ℝ, 0 < κ ∧
              Tendsto (fun t : ℝ => Real.exp (-L * t) • (NormedSpace.exp (t • M)).mulVec x)
                atTop (𝓝 (κ • v))))

end WantedExt.Biology
