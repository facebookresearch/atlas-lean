/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.Constructions
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

@[expose] public section

namespace MathlibExt.Combinatorics.HyperbolicityDirectionWanted

noncomputable def linePolynomial (d : ℕ) (A : MvPolynomial (Fin d) ℂ)
    (x v : Fin d → ℝ) : Polynomial ℂ :=
  MvPolynomial.eval₂ Polynomial.C
    (fun i => Polynomial.C (x i : ℂ) + Polynomial.C (v i : ℂ) * Polynomial.X) A

/-- **Hyperbolicity in a real direction.** For `d ≥ 1` and a homogeneous complex polynomial
`A` in `d` variables of degree `m ≥ 1`, `P.1 v` says the real vector `v` is a hyperbolicity
direction for `A`: `A(v) ≠ 0`, and for every `x ∈ ℝᵈ` every complex root `t` of the
univariate polynomial `A(x + tv)` in `t` is real. For `v` with `P.1 v`, `P.2 v` is
`K_v(A)`: the connected component containing `v` of the set of hyperbolicity directions
for `A`, as a set of real vectors. The bound `d ≥ 1` is the source's standing convention
on the number of variables.

Source: Robin Pemantle, Mark C. Wilson and Stephen Melczer, *Analytic Combinatorics in
Several Variables*, expanded second edition, Cambridge University Press, 2024, §11.2.1,
Definition 11.12 and the following paragraph, printed p. 365.
[Author PDF](https://acsvproject.com/PemantleWilsonMelczer23.pdf). -/
public def_wanted hyperbolicityDirection (d : ℕ) (hd : 1 ≤ d) (m : ℕ) (hm : 1 ≤ m)
    (A : MvPolynomial (Fin d) ℂ) (hA : A.IsHomogeneous m) :
    {P : ((Fin d → ℝ) → Prop) × ((Fin d → ℝ) → Set (Fin d → ℝ)) //
      (∀ v, P.1 v ↔
        MvPolynomial.eval (fun i => (v i : ℂ)) A ≠ 0 ∧
        ∀ x : Fin d → ℝ, ∀ t : ℂ,
          (linePolynomial d A x v).IsRoot t → ∃ r : ℝ, (r : ℂ) = t) ∧
      (∀ v, ∀ hv : P.1 v,
        P.2 v = Subtype.val '' connectedComponent (⟨v, hv⟩ : Subtype P.1)) }

end MathlibExt.Combinatorics.HyperbolicityDirectionWanted
