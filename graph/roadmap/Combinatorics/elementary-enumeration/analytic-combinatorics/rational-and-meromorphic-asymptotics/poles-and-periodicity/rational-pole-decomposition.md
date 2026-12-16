# Decomposition of a complex rational function at its poles

Let $N,D\in\mathbb C[z]$ be coprime polynomials with $D(0)\ne 0$, and let $F(z)=N(z)/D(z)$ wherever $D(z)\ne 0$. Let $A$ be the finite set of distinct roots of $D$ in $\mathbb C$, and for $\alpha\in A$ let $m_\alpha\ge 1$ be the multiplicity of $\alpha$ as a root of $D$. Then:

- every $\alpha\in A$ is nonzero, $F$ is holomorphic at every point of $\mathbb C\setminus A$, and at each $\alpha\in A$ the meromorphic order of $F$ is $-m_\alpha$, so $F$ has a pole of order exactly $m_\alpha$ there;
- there are a polynomial $Q\in\mathbb C[z]$ and complex numbers $c_{\alpha,j}$, for $\alpha\in A$ and $1\le j\le m_\alpha$, with $c_{\alpha,m_\alpha}\ne 0$ for every $\alpha\in A$, such that for every $z\in\mathbb C\setminus A$

$$F(z)=Q(z)+\sum_{\alpha\in A}\sum_{j=1}^{m_\alpha}c_{\alpha,j}\Bigl(1-\frac{z}{\alpha}\Bigr)^{-j}.$$

If $D$ has no roots, that is, $D$ is a nonzero constant, then $A$ is empty, the double sum is empty and $F=Q$.

## Expansion

Start from the existence-only [partial fraction decomposition over $\mathbb C$](../../../../../Algebra/polynomials/partial-fraction-decomposition/rat-func-partial-fractions-complex.md), which applies [`Polynomial.mul_prod_pow_inverse_eq_quo_add_sum_rem_mul_pow_inverse`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/PartialFractions.lean#L339) after making the denominator monic and splitting it into the pairwise coprime powers $(z-\alpha)^{m_\alpha}$. Each term $g/(z-\alpha)^k$ with constant $g$ equals $(-\alpha)^{-k}g\,(1-z/\alpha)^{-k}$, which needs $\alpha\ne 0$. Read the orders from the [order of a quotient of polynomials](../../../../../Analysis/complex-analysis/cauchy-theory/meromorphic-functions-on-the-riemann-sphere/meromorphic-order-at-eval-div.md): coprimality gives $N(\alpha)\ne 0$ at each $\alpha\in A$, so the order there is $-m_\alpha$, and a vanishing top coefficient $c_{\alpha,m_\alpha}$ would make the order larger.

## Proof depends on

- [Partial fraction decomposition over $\mathbb{C}$](../../../../../Algebra/polynomials/partial-fraction-decomposition/rat-func-partial-fractions-complex.md)
- [Meromorphic Order At eval div](../../../../../Analysis/complex-analysis/cauchy-theory/meromorphic-functions-on-the-riemann-sphere/meromorphic-order-at-eval-div.md)

## Sources

- Robin Pemantle, Mark C. Wilson and Stephen Melczer, *Analytic Combinatorics in Several Variables*, expanded 2nd ed., Cambridge University Press, 2024, [§3.1, the decomposition of $p/q$ before Proposition 3.1, pp. 76–77](https://acsvproject.com/PemantleWilsonMelczer23.pdf).
- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§IV.5.1, proof of Theorem IV.9, p. 256](https://ac.cs.princeton.edu/home/AC.pdf).
