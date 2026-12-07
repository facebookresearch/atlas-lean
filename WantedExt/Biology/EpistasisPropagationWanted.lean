/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Dynamics.SystemsBiology
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

namespace WantedExt.Biology.EpistasisPropagationWanted

open Finset Matrix Filter Topology

/-- The generator of the first-order kinetics with rates `k`, where `k i j` is the rate of `i → j`:
the matrix whose off-diagonal entry `(i, j)` is `k j i` and whose diagonal entry `(i, i)` is
`-∑ l, k i l` (the sum includes `l = i`). It acts on concentration columns, so when every `k i i` is
`0` (as `epistasis_propagation` assumes), `generator k *ᵥ S` is the vector of rates of change of the
concentrations `S`. -/
noncomputable def generator {V : Type*} [Fintype V] [DecidableEq V]
    (k : V → V → ℝ) : Matrix V V ℝ :=
  fun i j => if i = j then -(∑ l, k i l) else k j i

noncomputable def internalMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (k : V → V → ℝ) (I : Finset V) : Matrix I I ℝ :=
  (generator k).submatrix Subtype.val Subtype.val

/-- A module has two distinct ports and no other connections to its exterior. -/
def IsTwoPortModule {V : Type*} [DecidableEq V] (k : V → V → ℝ)
    (I : Finset V) (a b : V) : Prop :=
  a ≠ b ∧ a ∉ I ∧ b ∉ I ∧
    ∀ i ∈ I, ∀ j ∉ I, j ≠ a → j ≠ b → k i j = 0 ∧ k j i = 0

/-- Quasi-steady concentrations for the internal set `I` given the concentrations `s`: outside `I`
they are `s`; on `I` they are `-(internalMatrix k I)⁻¹` applied to the inflows
`u ↦ ∑ j ∉ I, k j u * s j`, so that the internal rates of change vanish. Here `internalMatrix k I`
is `generator k` restricted to `I × I`, and the definition is meant for it nonsingular. -/
noncomputable def quasiSteady {V : Type*} [Fintype V] [DecidableEq V]
    (k : V → V → ℝ) (I : Finset V) (s : V → ℝ) : V → ℝ :=
  fun i => if h : i ∈ I then
    -(∑ u : I, (internalMatrix k I)⁻¹ ⟨i, h⟩ u * ∑ j ∈ Iᶜ, k j u * s j)
  else s i

/-- Off-diagonal rates after Schur-complement elimination of `I`; eliminated vertices
remain as isolated vertices. The effective forward rate of a module is `reducedRate k I a b`. -/
noncomputable def reducedRate {V : Type*} [Fintype V] [DecidableEq V]
    (k : V → V → ℝ) (I : Finset V) : V → V → ℝ :=
  fun i j => if i ∈ I ∨ j ∈ I ∨ i = j then 0 else
    k i j - ∑ u : I, ∑ v : I, k u j * (internalMatrix k I)⁻¹ u v * k i v

/-- Replace the reduced module's rate by `z`, keeping its equilibrium ratio fixed. -/
noncomputable def replaceModule {V : Type*} [Fintype V] [DecidableEq V]
    (k : V → V → ℝ) (w : V → ℝ) (I : Finset V) (a b : V) (z : ℝ) : V → V → ℝ :=
  fun i j => if i = a ∧ j = b then z else
    if i = b ∧ j = a then z * w a / w b else reducedRate k I i j

/-- The relative effect `(g (y * (1 + d)) - g y) / g y` on the phenotype `g` of changing its
argument `y` by the relative amount `d`, that is `g (y * (1 + d)) / g y - 1`. Meaningful when
`g y ≠ 0`. -/
noncomputable def relativeEffect (g : ℝ → ℝ) (y d : ℝ) : ℝ :=
  (g (y * (1 + d)) - g y) / g y

/-- The epistasis coefficient `(dAB - dA - dB) / (2 * dA * dB)` of two mutations with relative
effects `dA`, `dB` and joint relative effect `dAB` (Kryazhimskiy 2021, Equation 5). Meaningful when
`dA ≠ 0` and `dB ≠ 0`. -/
noncomputable def epistasis (dA dB dAB : ℝ) : ℝ :=
  (dAB - dA - dB) / (2 * dA * dB)

/-- The output reaction has unit enzyme level and steady flux `g y`; the other enzyme
coordinate is the input effective rate `y`. This uses the systems-biology
flux control coefficient. -/
noncomputable def firstControl (g : ℝ → ℝ) (y : ℝ) : ℝ :=
  MathlibExt.Biology.Dynamics.SystemsBiology.fluxControl
    (fun (r : Bool) (s : Unit → ℝ) => if r then s () else 1)
    (fun e (_ : Unit) => g (e false))
    (fun r => if r then 1 else y) true false

noncomputable def secondControl (g : ℝ → ℝ) (y : ℝ) : ℝ :=
  deriv (deriv g) y * y ^ 2 / g y

noncomputable def affinePropagation (C H ε : ℝ) : ℝ :=
  ε / C + H / (2 * C ^ 2)

/-- The epistasis at the output `g` of two mutations with relative effects `d.1`, `d.2` on the input
`y` and input epistasis `ε`. The joint input effect is then `d.1 + d.2 + 2 * ε * d.1 * d.2`, and the
value is `epistasis` of `relativeEffect g y d.1`, `relativeEffect g y d.2` and
`relativeEffect g y (d.1 + d.2 + 2 * ε * d.1 * d.2)`. -/
noncomputable def outputEpistasis (g : ℝ → ℝ) (y ε : ℝ) (d : ℝ × ℝ) : ℝ :=
  epistasis (relativeEffect g y d.1) (relativeEffect g y d.2)
    (relativeEffect g y (d.1 + d.2 + 2 * ε * d.1 * d.2))

/-- **Propagation of epistasis through nested metabolic modules.** A finite network of
first-order reversible reactions is parameterized by positive equilibrium concentrations `w`:
`k i j * w i = k j i * w j`. Mutations change rates while keeping these equilibrium ratios
fixed. `I` and `J` are the inner and outer internal metabolites, with distinct ports `(a,b)`
and `(p,q)`. Nonsingular internal matrices specify the domain of quasi-steady elimination;
positive effective rates specify the domain of relative effects and flux control.

Elimination preserves exterior concentration dynamics, and the inner effective rate depends
only on its own reactions. The outer effective rate factors through the inner rate as `g y`.
The control coefficients obey `0 ≤ C ≤ 1` and `-2 C (1-C) ≤ H ≤ 0`. For `0 < C < 1` the
fixed point `-H / (2 C (1-C))` lies in `[0,1]`. At `C = 1` the map is the identity; at
`C = 0` both derivatives vanish and normalized propagation is not asserted.

For nonzero small individual mutation effects, the output epistasis tends to the affine map
`ε/C + H/(2 C²)`. Negative epistasis stays negative with at least the same magnitude;
epistasis above one stays above one with at least the same magnitude. Thus only the open
weak-positive regime can change among the three open regimes. These are statements about
limiting epistasis, not inequalities for arbitrary finite mutations.

Source: S. Kryazhimskiy, "Emergence and propagation of epistasis in metabolic networks", eLife 10
(2021), e60200, equations (1)–(8) and Theorem 1. The source states equation (6) and Theorem 1 for
modules in the sense of its Definition 1 (two I/O metabolites, every internal metabolite on a simple
path between them within the module) in a network obeying Haldane's relations, with `0 ≤ C ≤ 1` and
`0 ≤ -H / (2 C (1-C)) ≤ 1`. The source does not prove the statement for two-port sets without that
path condition, nor the clauses at `C = 0` and `C = 1`. https://doi.org/10.7554/eLife.60200 -/
theorem_wanted epistasis_propagation {V : Type*} [Fintype V] [DecidableEq V]
    (k : V → V → ℝ) (w : V → ℝ) (I J : Finset V) (a b p q : V)
    (hk : ∀ i j, 0 ≤ k i j) (hdiag : ∀ i, k i i = 0)
    (hw : ∀ i, 0 < w i) (hbalance : ∀ i j, k i j * w i = k j i * w j)
    (hμ : IsTwoPortModule k I a b) (hν : IsTwoPortModule k J p q)
    (hnested : I ⊆ J) (ha : a ∈ insert p (insert q J))
    (hb : b ∈ insert p (insert q J))
    (hI : (internalMatrix k I).det ≠ 0) (hJ : (internalMatrix k J).det ≠ 0)
    (hy : 0 < reducedRate k I a b) (hY : 0 < reducedRate k J p q) :
    let y := reducedRate k I a b
    let g := fun z => reducedRate (replaceModule k w I a b z) (J \ I) p q
    let C := firstControl g y
    let H := secondControl g y
    (∀ K : Finset V, K = I ∨ K = J → ∀ s : V → ℝ,
      (∀ i ∈ K, (generator k).mulVec (quasiSteady k K s) i = 0) ∧
      (∀ i ∉ K, (generator k).mulVec (quasiSteady k K s) i =
        (generator (reducedRate k K)).mulVec s i)) ∧
    (∀ k' : V → V → ℝ, IsTwoPortModule k' I a b →
      (∀ i ∈ insert a (insert b I), ∀ j ∈ insert a (insert b I), k' i j = k i j) →
      reducedRate k' I a b = y) ∧
    g y = reducedRate k J p q ∧
    (∀ k' : V → V → ℝ,
      (∀ i j, 0 ≤ k' i j) → (∀ i, k' i i = 0) →
      (∀ i j, k' i j * w i = k' j i * w j) →
      (∀ i j, ¬ (i ∈ insert a (insert b I) ∧ j ∈ insert a (insert b I)) →
        k' i j = k i j) →
      (internalMatrix k' I).det ≠ 0 → 0 < reducedRate k' I a b →
      reducedRate k' J p q = g (reducedRate k' I a b)) ∧
    (∀ z : ℝ, 0 < z →
      (internalMatrix (replaceModule k w I a b z) (J \ I)).det ≠ 0) ∧
    ContDiffAt ℝ 2 g y ∧
    DifferentiableAt ℝ
      (fun e : Bool → ℝ =>
        MathlibExt.Biology.Dynamics.SystemsBiology.steadyFlux
          (fun (r : Bool) (s : Unit → ℝ) => if r then s () else 1)
          (fun e (_ : Unit) => g (e false)) e true)
      (fun r => if r then 1 else y) ∧
    C = deriv g y * y / g y ∧
    (0 ≤ C ∧ C ≤ 1) ∧
    (-2 * C * (1 - C) ≤ H ∧ H ≤ 0) ∧
    (C = 0 → deriv g y = 0 ∧ deriv (deriv g) y = 0) ∧
    (C = 1 → ∀ ε : ℝ, affinePropagation C H ε = ε) ∧
    (0 < C ∧ C < 1 →
      let εbar := -H / (2 * C * (1 - C))
      (0 ≤ εbar ∧ εbar ≤ 1) ∧ affinePropagation C H εbar = εbar) ∧
    (0 < C → ∀ ε : ℝ,
      (∀ᶠ d : ℝ × ℝ in 𝓝[{d : ℝ × ℝ | d.1 ≠ 0 ∧ d.2 ≠ 0}] (0, 0),
        relativeEffect g y d.1 ≠ 0 ∧ relativeEffect g y d.2 ≠ 0) ∧
      (∀ E : (ℝ × ℝ) → ℝ,
        Tendsto E (𝓝[{d : ℝ × ℝ | d.1 ≠ 0 ∧ d.2 ≠ 0}] (0, 0)) (𝓝 ε) →
        Tendsto (fun d => outputEpistasis g y (E d) d - affinePropagation C H (E d))
          (𝓝[{d : ℝ × ℝ | d.1 ≠ 0 ∧ d.2 ≠ 0}] (0, 0)) (𝓝 0) ∧
        Tendsto (fun d => outputEpistasis g y (E d) d)
          (𝓝[{d : ℝ × ℝ | d.1 ≠ 0 ∧ d.2 ≠ 0}] (0, 0))
          (𝓝 (affinePropagation C H ε))) ∧
      (ε < 0 → affinePropagation C H ε ≤ ε ∧ affinePropagation C H ε < 0) ∧
      (1 < ε → ε ≤ affinePropagation C H ε ∧ 1 < affinePropagation C H ε) ∧
      ((ε < 0 ∧ ¬ affinePropagation C H ε < 0) ∨
        (1 < ε ∧ ¬ 1 < affinePropagation C H ε) ∨
        (0 < ε ∧ ε < 1 ∧
          (affinePropagation C H ε ≤ 0 ∨ 1 ≤ affinePropagation C H ε)) →
        0 < ε ∧ ε < 1))

end WantedExt.Biology.EpistasisPropagationWanted
