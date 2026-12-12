# Hidden Field Equations (HFE) multivariate trapdoor

Patarin's Hidden Field Equations (HFE) trapdoor lifts a multivariate quadratic map $\mathcal{P} : \mathbb{F}_q^n \to \mathbb{F}_q^n$ from a sparse univariate polynomial $F(X)$ of bounded degree $D$ over the extension field $\mathbb{F}_{q^n}$, hidden by secret affine bijections $S$ and $T$.

Let $\mathbb{F}_q$ be a finite field, $n \ge 1$, and fix an $\mathbb{F}_q$-linear isomorphism $\phi : \mathbb{F}_q^n \xrightarrow{\sim} \mathbb{F}_{q^n}$ to the degree-$n$ extension field. Fix a degree bound $D \ge 2$ (small enough that univariate root finding of degree-$D$ polynomials over $\mathbb{F}_{q^n}$ via Cantor–Zassenhaus or Berlekamp is efficient).

1. **Central HFE polynomial:** Choose a univariate polynomial $F \in \mathbb{F}_{q^n}[X]$ of degree at most $D$ supported only on Frobenius-quadratic, Frobenius-linear, and constant exponents:

$$
F(X) = \sum_{\substack{0 \le i \le j < n \\ q^i + q^j \le D}} \alpha_{ij} X^{q^i + q^j} + \sum_{\substack{0 \le i < n \\ q^i \le D}} \beta_i X^{q^i} + \gamma, \qquad \alpha_{ij}, \beta_i, \gamma \in \mathbb{F}_{q^n}.
$$

Because $X \mapsto X^{q^i}$ is $\mathbb{F}_q$-linear, $\phi^{-1} \circ F \circ \phi : \mathbb{F}_q^n \to \mathbb{F}_q^n$ is a tuple of $n$ multivariate polynomials of total degree at most $2$ over $\mathbb{F}_q$.
2. **Public key and trapdoor inversion:** Choose two secret invertible affine maps $S, T : \mathbb{F}_q^n \to \mathbb{F}_q^n$ and publish $\mathcal{P} = S \circ \phi^{-1} \circ F \circ \phi \circ T$. Given $y \in \mathbb{F}_q^n$, the trapdoor holder computes $Y = \phi(S^{-1}(y))$, finds all roots of $F(X) = Y$ in $\mathbb{F}_{q^n}$ in time polynomial in $D, n, \log q$, and outputs $T^{-1}(\phi^{-1}(X))$.

## Depends on

- [Multivariate Quadratic (MQ) problem over a finite field](multivariate-quadratic-problem.md)

## Proof depends on

None.

## Sources

- J. Patarin, "Hidden Fields Equations (HFE) and Isomorphisms of Polynomials (IP): Two New Families of Asymmetric Algorithms", *EUROCRYPT 1996*, LNCS 1070, Springer, 1996, Sections 3–4 ([DOI 10.1007/3-540-68339-9_4](https://doi.org/10.1007/3-540-68339-9_4)).
