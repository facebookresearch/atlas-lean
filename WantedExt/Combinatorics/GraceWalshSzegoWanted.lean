/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import PhyslibExt.CondensedMatter.IsingModel.LeeYang.LeeYangAsano

/-!
# The Grace–Walsh–Szegő coincidence theorem on a centred disc

A symmetric polynomial that is affine in each of its variables separately has a zero in an
open polydisc centred at the origin only if its restriction to the diagonal has a zero in the
open disc of the same radius. On the graph, the page on diagonal minimality for symmetric
multi-affine denominators uses this in its proof. The multi-affine condition is
`StatMech.LeeYang.IsMultiAffine`, applied to the evaluation map of the polynomial.

## References

* [R. Pemantle, M. C. Wilson and S. Melczer, *Analytic Combinatorics in Several Variables*
  (§6.4, Lemma 6.43, p. 175)][pemantle2024acsv]
-/

@[expose] public section

namespace MathlibExt.Combinatorics

/-- **Grace–Walsh–Szegő coincidence theorem on a centred disc.** Let $d \ge 1$ be an integer,
$R > 0$ a real number and $Q \in \mathbb{C}[z_1, \dots, z_d]$ a complex polynomial in $d$
variables. Suppose that $Q$ is symmetric, meaning that permuting its variables does not change
it, and multi-affine, meaning that for each $j$, once the variables other than $z_j$ are fixed,
what remains is a function $a + b z_j$ of $z_j$ with $a, b \in \mathbb{C}$; for a polynomial,
this says that no variable occurs in a monomial with an exponent above $1$. If $Q$ vanishes at
a point $(w_1, \dots, w_d) \in \mathbb{C}^d$ with $|w_j| < R$ for all $j$, then its diagonal
restriction $t \mapsto Q(t, t, \dots, t)$ vanishes at some $t \in \mathbb{C}$ with $|t| < R$.

This is the open-disc case of the coincidence theorem; other circular regions are not covered.

Source: [R. Pemantle, M. C. Wilson and S. Melczer, *Analytic Combinatorics in Several Variables*
(§6.4, Lemma 6.43, p. 175)][pemantle2024acsv], stated there for symmetric multi-affine polynomials,
with no condition on $d$ or $R$. -/
public theorem_wanted grace_walsh_szego_disc (d : ℕ) (hd : 1 ≤ d) (R : ℝ) (hR : 0 < R)
    (Q : MvPolynomial (Fin d) ℂ) (hQ : Q.IsSymmetric)
    (hQaff : StatMech.LeeYang.IsMultiAffine fun z : Fin d → ℂ => MvPolynomial.eval z Q)
    (hzero : ∃ w : Fin d → ℂ, (∀ j, ‖w j‖ < R) ∧ MvPolynomial.eval w Q = 0) :
    ∃ x : ℂ, ‖x‖ < R ∧ MvPolynomial.eval (fun _ => x) Q = 0

end MathlibExt.Combinatorics
