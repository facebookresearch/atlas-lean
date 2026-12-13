/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.FieldTheory.Finite.GaloisField

@[expose] public noncomputable section

namespace WantedExt.AlgebraicGeometry.PrimePowerHasseCoefficient

/-- For a semiring $K$, a polynomial $f \in K[x]$ and a natural number $n$, put
$d = \max(n - 1, 0)$; this is the coefficient of $x^d$ in $f^{\lfloor d/2 \rfloor}$. -/
def hasseCoefficient {K : Type*} [Semiring K] (f : Polynomial K) (n : ℕ) : K :=
  (f ^ ((n - 1) / 2)).coeff (n - 1)

/-- **The prime-power Hasse coefficient is a field norm.** Let $p$ be an odd prime,
$r \ge 1$, and $f \in \mathbb{F}_{p^r}[x]$ have degree at most three. For the same
polynomial $f$ at every stage, put $A_{p^s} = [x^{p^s-1}]f(x)^{(p^s-1)/2}$.
Then $A_{p^{s+1}} = A_{p^s} A_p^{p^s}$ for every $s \ge 1$, and
$A_{p^r} = \operatorname{Nm}_{\mathbb{F}_{p^r}/\mathbb{F}_p}(A_p)$, with the norm
embedded back into $\mathbb{F}_{p^r}$.

Source: Joseph H. Silverman, *The Arithmetic of Elliptic Curves*, second edition,
GTM 106, Springer (2009), Theorem V.4.1(a), proof, pp. 149–150, especially the
recurrence on p. 150. https://doi.org/10.1007/978-0-387-09494-6 -/
theorem_wanted prime_power_hasse_coefficient_eq_norm
    (p r : ℕ) [Fact p.Prime] (hodd : Odd p) (hr : 1 ≤ r)
    (f : Polynomial (GaloisField p r)) (hf : f.natDegree ≤ 3) :
    (∀ (s : ℕ), 1 ≤ s →
      hasseCoefficient f (p ^ (s + 1)) =
        hasseCoefficient f (p ^ s) * hasseCoefficient f p ^ (p ^ s)) ∧
    hasseCoefficient f (p ^ r) =
      algebraMap (ZMod p) (GaloisField p r)
        (Algebra.norm (ZMod p) (hasseCoefficient f p))

end WantedExt.AlgebraicGeometry.PrimePowerHasseCoefficient
