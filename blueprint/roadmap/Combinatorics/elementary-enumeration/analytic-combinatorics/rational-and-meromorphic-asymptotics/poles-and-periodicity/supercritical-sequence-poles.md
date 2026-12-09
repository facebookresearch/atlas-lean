# Location and order of the first poles of a supercritical sequence

Let $F=1/(1-G)$ be supercritical, and let $\rho$ be the radius of convergence of $G$. Let $d$ be the period of $1+G$, equivalently the gcd of the positive indices with nonzero coefficient in $G$. There is a unique $\sigma\in(0,\rho)$ with $G(\sigma)=1$, and $G'(\sigma)>0$. The Taylor series of $F$ at $0$ has radius $\sigma$, and its meromorphic extension in $|z|<\rho$ has exactly the poles

$$\{\sigma u:u\in\mathbb C,\ u^d=1\}$$

in $|z|\le\sigma$. All these poles are simple. The positive pole is the only one on the circle if and only if $d=1$.



## Expansion

Find the positive crossing by strict increase of $G(x)$ from $0$ to its radial limit, using the nonnegative coefficients and at least one positive coefficient of positive index. The same coefficient condition makes $G'(\sigma)>0$. For $|z|<\sigma$, the triangle inequality gives $|G(z)|\le G(|z|)<1$, so there is no pole there. On $|z|=\sigma$, apply the equality test to $1+G$, whose constant term fixes the phase. For $u^d=1$, the support factorisation of $1+G$ has shift $0$ since its constant term is nonzero; the rotation identity $G(uz)=G(z)$ then holds throughout the convergence disc by the power series. Differentiating it gives $uG'(u\sigma)=G'(\sigma)$, so every listed zero of $1-G$ is simple. Attach the [local analytic zero factorisation](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Analytic/Order.lean#L92) and the [pole-order characterisation](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Meromorphic/Order.lean#L97) to justify passing to the reciprocal. Cauchy's disc theory and the pole at $\sigma$ give the claimed Taylor radius without continuing $G$ past $\rho$.

## Depends on

- [Supercritical sequence generating function](supercritical-sequence.md)
- [Span and period of a coefficient support](support-span.md)

## Proof depends on

- [The period of a support is the gcd of its gaps](support-period-gcd.md)
- [Factorisation on a single residue class](span-factorisation.md)
- [Equality in the radial bound for a nonnegative series](radial-equality-nonnegative-series.md)
- [A function holomorphic on a closed disc is the sum of its Cauchy power series](../../../../../Analysis/complex-analysis/cauchy-theory/cauchy-integral-theorem-and-formula/differentiable-on-has-f-power-series-on-ball.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§IV.6.1, support factorisation, p. 266, and sequence case of Proposition IV.3, pp. 267–268; §V.2.2, crossing, local expansion and period condition in Theorem V.1 and its proof, pp. 294–295](https://ac.cs.princeton.edu/home/AC.pdf).
- Flajolet and Sedgewick, [author errata, p. 294, line −8](https://ac.cs.princeton.edu/errata): the local expansion is at $\sigma$.
