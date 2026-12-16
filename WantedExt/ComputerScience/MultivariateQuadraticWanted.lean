/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Algebra.MvPolynomial.Multilinearize
public import Mathlib.Probability.ProbabilityMassFunction.Basic

@[expose] public section

namespace MultivariateQuadratic

open scoped BigOperators ENNReal

def QuadraticMap (F : Type*) [Field F] (n m : ℕ) :=
  { P : Fin m → MvPolynomial (Fin n) F // ∀ k, (P k).totalDegree ≤ 2 }

def evaluate {F : Type*} [Field F] {n m : ℕ}
    (P : QuadraticMap F n m) (x : Fin n → F) : Fin m → F :=
  fun k => MvPolynomial.eval x (P.val k)

open scoped Classical in
/-- **Multivariate Quadratic (MQ) problem over a finite field.** For a finite field
$F$ of order $q$ and positive integers $n,m$, an input map is a family of $m$
polynomials in $n$ variables of total degree at most two, including constant and
linear polynomials. The problem consists of a decision predicate $D$, a search
relation $S$ on targets promised to be in the image, and a random-instance law $μ$.
Its defining conditions are $D(P,y) ↔ ∃ x, P(x)=y$ and
$S(P,y)=\{x ∈ F^n \mid P(x)=y\}$: every satisfying preimage is a valid search output.
The law $μ$ samples $P$ and $s ∈ F^n$ uniformly and independently and returns
$(P,P(s))$. Equivalently, $μ(P,y)$ is the sum over seeds $s$ with $P(s)=y$ of
$1/(|\mathrm{QuadraticMap}(F,n,m)|\cdot q^n)$.

Sources: J. Patarin and L. Goubin, *Trapdoor One-Way Permutations and Multivariate
Polynomials*, ICICS 1997, Section 2,
[DOI 10.1007/BFb0028491](https://doi.org/10.1007/BFb0028491);
M. R. Garey and D. S. Johnson, *Computers and Intractability*, 1979,
Appendix A7.2, Problem AN9. -/
public def_wanted multivariateQuadratic (F : Type*) [Field F] [Fintype F]
    (n m : ℕ) (hn : 0 < n) (hm : 0 < m) :
    { MQ : ((QuadraticMap F n m → (Fin m → F) → Prop) ×
        (∀ P : QuadraticMap F n m,
          { y : Fin m → F // ∃ x : Fin n → F, evaluate P x = y } →
            Set (Fin n → F))) × PMF (QuadraticMap F n m × (Fin m → F)) //
      (∀ P y, MQ.1.1 P y ↔ ∃ x : Fin n → F, evaluate P x = y) ∧
      (∀ P y x, x ∈ MQ.1.2 P y ↔ evaluate P x = y.val) ∧
      (∀ P y, MQ.2 (P, y) = ∑ s : Fin n → F,
        if evaluate P s = y then
          ((Nat.card (QuadraticMap F n m) : ℝ≥0∞) *
            Fintype.card (Fin n → F))⁻¹ else 0) }

end MultivariateQuadratic
