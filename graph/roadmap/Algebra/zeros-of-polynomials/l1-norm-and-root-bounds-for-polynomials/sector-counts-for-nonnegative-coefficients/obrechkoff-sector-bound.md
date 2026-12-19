# Obrechkoff's bound for polynomial roots in a sector

Let $P\in\mathbb R[X]$ have degree $d\ge1$ and suppose each coefficient of $P$ is nonnegative. For $0<\alpha<\pi/2$, let $N_P(\alpha)$ count, with multiplicity, the complex roots $z\ne0$ of $P$ for which $|\operatorname{Arg}z|\le\alpha$, where $\operatorname{Arg}$ denotes the principal argument.

Obrechkoff's inequality states that

$$
N_P(\alpha)\le \frac{2\alpha d}{\pi}.
$$

The sector is centered on the positive real axis and includes both boundary rays. A root at the origin contributes nothing to $N_P(\alpha)$; the degree on the right is that of $P$ itself.

## Depends on

- [Polynomials in one variable over a semiring](../../../polynomials/univariate-polynomial-arithmetic/polynomial-ring.md), here with real coefficients and roots taken over $\mathbb C$.
- [Principal argument](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/the-principal-logarithm-of-a-product/principal-argument.md) defines the angle used to select nonzero roots.
- [Nonconstant complex polynomials have a root](../../real-rooted-polynomials/roots-ne-zero-of-nat-degree-pos.md) gives splitting into linear factors by iteration, and [Sum root Multiplicity eq nat Degree](../../../../Analysis/complex-analysis/cauchy-theory/meromorphic-functions-on-the-riemann-sphere/sum-root-multiplicity-eq-nat-degree.md) identifies the total multiplicity with $d$.

## Proof depends on

- Eremenko–Fryntov, §1, p. 2, assign mass $m/d$ to a root of multiplicity $m$; real coefficients make this probability measure invariant under complex conjugation.
- The coefficient triangle inequality $|P(z)|\le P(|z|)$ gives the radial domination (3) for the logarithmic potential (2) of the root measure, since this potential differs from $d^{-1}\log|P|$ by a constant.
- For the sector mass $m(t)$ in (4), [Monotonicity of a measure](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure-mono.md) gives monotonicity in $t$ as the sector expands.
- The averaged estimate (5) in Eremenko–Fryntov's Theorem 1 is used at $a=2\alpha$ in (6) to bound $m(\alpha)$ (p. 3).
- [Empirical root measure of a polynomial](empirical-root-measure.md)
- [Radial domination of the empirical root potential](radial-domination-of-root-potential.md)
- [Averaged sector bound for logarithmic potentials](averaged-sector-bound.md)
- [Pointwise sector bound from the averaged bound](pointwise-sector-bound-from-average.md)

## Expansion


Use the empirical root measure and radial domination of its logarithmic potential to apply the averaged sector bound. The deduction at twice the sector angle bounds the closed-sector mass, which is the root count divided by the degree. To establish the averaged bound, follow Eremenko–Fryntov, §2, pp. 3–5: first use the approximation result of Bergweiler–Eremenko [2], cited on p. 3, to reduce to measures whose closed support is bounded and excludes the origin. For those measures, switch to the potential $\int_{\mathbb C}\log|1-z/\zeta|\,d\mu(\zeta)$, which differs from (2) by an additive constant. Then develop the scale integral (7), the angular convolution (8)–(9), and the limiting-kernel and integration-by-parts argument.

## Sources

- A. Eremenko and A. Fryntov, [*Remarks on the Obrechkoff inequality*](https://doi.org/10.1090/proc/12738), *Proceedings of the American Mathematical Society* **144** (2016), no. 2, 703–707. Locators for [arXiv:1409.4849v1](https://arxiv.org/abs/1409.4849v1): Obrechkoff's polynomial statement, p. 1; multiplicity convention and (1)–(3), p. 2; Theorem 1 and (4)–(6), p. 3.
