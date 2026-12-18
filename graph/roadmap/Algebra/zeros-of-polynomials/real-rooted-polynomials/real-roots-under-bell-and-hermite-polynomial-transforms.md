# Real roots under the Bell and Hermite polynomial transforms

Let $g(t)=\sum_{k=0}^{m}c_k t^k$ have real coefficients. Define the Bell polynomials $B_k$ and the physicists' Hermite polynomials $H_k$ by $B_0=H_0=1$ and, for $k\geq 0$,

$$ B_{k+1}(x)=x\bigl(B_k(x)+B_k'(x)\bigr), \qquad H_{k+1}(x)=2xH_k(x)-H_k'(x). $$

Using the coefficients of $g$ in the monomial basis, form the two polynomials $\sum_{k=0}^{m}c_kB_k(x)$ and $\sum_{k=0}^{m}c_kH_k(x)$. Then:

1. If every zero of $g$ is real and nonpositive, every zero of $\sum_{k=0}^{m}c_kB_k(x)$ is real.
2. If every zero of $g$ is real, every zero of $\sum_{k=0}^{m}c_kH_k(x)$ is real.

## Depends on

- [Real-rooted polynomials](is-real-rooted.md), applied after viewing the real coefficients in $\mathbb C$.
- [Polynomials in one variable over a semiring](../../polynomials/univariate-polynomial-arithmetic/polynomial-ring.md), for the finite coefficient expansion.
- [Generalized Bell polynomials](../../../Combinatorics/stirling-bell-eulerian/bell-fubini-numbers/generalized-bell-polynomials/gen-bell-polynomial.md), with $s=0$ and $h=1$ for the ordinary Bell polynomials.
- [Hermite polynomials in the oscillator convention](../../../Analysis/hilbert-spaces/orthogonal-systems-and-general-orthogonal-series/cartesian-hermite-eigenbases/physicists-hermite-polynomials.md): its Rodrigues-formula definition gives the same polynomials as the recurrence used here.

## Proof depends on

- [Nonconstant complex polynomials have a root](roots-ne-zero-of-nat-degree-pos.md), to factor a real-rooted input into real linear factors up to a constant.
- Mihoubi–Taharbouchet, Theorem 1 (p. 59), with $a_k=0$, gives the real-rootedness step for factors $t+b_k$: it allows $b_k\ge 0$ in the Bell case and arbitrary $b_k\in\mathbb R$ in the Hermite case.

## Expansion

Specialize Theorem 1 on p. 59 at $a_k=0$ for the linear factors of the input, using the Bell and Hermite identities (2) and (3) on p. 58.

## Related results

- [The probabilists’ Hermite polynomials](https://github.com/facebookresearch/atlas-lean/blob/51076c7944ebed2c64a1246dc7581b2dbad09f6f/graph/roadmap/Algebra/orthogonal-polynomials/hermite-polynomials-and-gaussian-derivatives/probabilists-hermite.md) uses the recurrence with $x$ rather than $2x$ multiplying the preceding term; it is not the normalization used here.
- [Exponential generating function of Ramanujan's Bell-type series (Entry 4)](../../../Analysis/sequences-and-series/power-series/touchard-polynomials-and-generalized-bell-series/ramanujan-part1-ch3-entry4.md), for the Bell generating function.

## Sources

- Miloud Mihoubi and Said Taharbouchet, [*Polynomials with real zeros via special polynomials*](https://doi.org/10.5802/crmath.147), *Comptes Rendus Mathématique* **359** (2021), no. 1, 57–64, Proposition 3 on p. 59. The root conditions are defined on p. 57 and the two polynomial sequences on p. 58.
