# Location and order of the first poles of a supercritical sequence

Let $G(z)=\sum_{n\ge 1}g_nz^n$ have nonnegative real coefficients and radius of convergence $\rho\in(0,\infty]$, and suppose the relation $F=1/(1-G)$ is supercritical. Let $\sigma$ be its crossing point, the unique real $\sigma\in(0,\rho)$ with $G(\sigma)=1$. Supercriticality forces some $g_n$ with $n\ge 1$ to be nonzero, so the support of the coefficient sequence of $1+G$ contains $0$ and at least one positive index. Let $d$ be the period of that sequence; it exists, and it is the greatest common divisor of the indices $n\ge 1$ with $g_n\ne 0$. When $G=g_az^a$ has a single nonzero coefficient, $d=a$.

On the disc $|z|<\rho$ the zeros of $1-G$ are isolated, and $F(z)=1/(1-G(z))$ is meromorphic there, with poles exactly at those zeros; near $0$, $F$ is holomorphic and is the sum of its Taylor series at $0$. Then:

- **Location.** The zeros of $1-G$ in the closed disc $|z|\le\sigma$ are exactly the $d$ points $\sigma u$ with $u\in\mathbb C$ and $u^d=1$. These are therefore the poles of $F$ in $|z|\le\sigma$, and $F$ is holomorphic at every other point of that closed disc, in particular on the open disc $|z|<\sigma$.
- **Order.** Each of these poles is simple: for $\zeta=\sigma u$ with $u^d=1$ there is a function $h$ holomorphic at $\zeta$ with $h(\zeta)\ne 0$ and $F(z)=h(z)/(z-\zeta)$ for all $z\ne\zeta$ in some neighbourhood of $\zeta$.
- **Radius.** The Taylor series of $F$ at $0$ has radius of convergence exactly $\sigma$.
- **The positive pole alone.** $\sigma$ is the only pole of $F$ on the circle $|z|=\sigma$ if and only if $d=1$.

## Depends on

- [Supercritical sequence generating function](../../is-supercritical-sequence.md)
- [Crossing point of a supercritical sequence](supercritical-sequence-crossing.md)
- [Span and period of a coefficient support](support-span.md)

## Proof depends on

- [The period of a support is the gcd of its gaps](support-period-gcd.md)
- [Factorisation on a single residue class](span-factorisation.md)
- [Equality in the radial bound for a nonnegative series](radial-equality-nonnegative-series.md)
- [A function holomorphic on a closed disc is the sum of its Cauchy power series](../../../../../Analysis/complex-analysis/cauchy-theory/cauchy-integral-theorem-and-formula/differentiable-on-has-f-power-series-on-ball.md)
- [Order of vanishing as a local factorisation](../../../../../Analysis/complex-analysis/cauchy-theory/isolated-singularities-laurent-series-and-residues/local-normal-form-of-holomorphic-functions/analytic-order-eq-nat-cast.md)
- [Order of a meromorphic function as a local factorisation](../../../../../Analysis/complex-analysis/cauchy-theory/isolated-singularities-laurent-series-and-residues/local-normal-form-of-holomorphic-functions/meromorphic-order-eq-int-iff.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§IV.6.1, Definition IV.5, the support factorisation and the period as a gcd, p. 266; Lemma IV.1 (the Daffodil Lemma) and its proof, pp. 266–267; the sequence case in the proof of Proposition IV.3, pp. 267–268; §V.2.2, the reduction to strongly aperiodic $G$ after Definition V.1, p. 294, and the proof of Theorem V.1, for the simple pole at $\sigma$, the radius $\sigma$ and $\sigma$ as the only pole on $|z|=\sigma$, pp. 294–295](https://ac.cs.princeton.edu/home/AC.pdf).
- Flajolet and Sedgewick, [author errata, p. 294, line −8](https://ac.cs.princeton.edu/errata): the local expansion is at $\sigma$.
