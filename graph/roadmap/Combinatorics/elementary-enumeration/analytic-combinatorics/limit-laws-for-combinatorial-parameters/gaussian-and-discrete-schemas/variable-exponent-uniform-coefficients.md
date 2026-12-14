# Uniform coefficient estimate under a variable singular exponent

Let $0<\rho<r$ and $\epsilon>0$. Let $A(z,u)$ and $B(z,u)$ be holomorphic on a neighbourhood of the closed polydisc $|z|\le r$, $|u-1|\le\epsilon$, let $\alpha(u)$ be holomorphic on a neighbourhood of $|u-1|\le\epsilon$ with $\alpha(1)\in\mathbb R\setminus\{0,-1,-2,\ldots\}$, and let $C(z)$ be holomorphic on a neighbourhood of $|z|\le r$ with exactly one zero there, a simple zero at $\rho$, and $B(\rho,1)\ne0$. Write $C(z)=(1-z/\rho)Q(z)$, with $Q$ holomorphic and zero-free on $|z|\le r$, so that $Q(\rho)=-\rho C'(\rho)$. Fix a holomorphic logarithm of $Q$ on that disc, and for $z$ off the segment $[\rho,r]$ set

$$
F(z,u)=A(z,u)+B(z,u)\,(1-z/\rho)^{-\alpha(u)}Q(z)^{-\alpha(u)},
$$

with the [principal power](../../../../../Analysis/special-functions/elementary-transcendental-functions/principal-logarithm-holomorphic.md) of $1-z/\rho$ and the fixed logarithm for the powers of $Q$.

**Lemma.** There is $\epsilon'\in(0,\epsilon]$ such that, uniformly for $|u-1|\le\epsilon'$, the Taylor coefficients of $F(\cdot,u)$ at $0$ satisfy

$$
[z^n]F(z,u)=\frac{B(\rho,u)\,Q(\rho)^{-\alpha(u)}}{\Gamma(\alpha(u))}\,\rho^{-n}n^{\alpha(u)-1}\bigl(1+O(n^{-1/2})\bigr)\qquad(n\longrightarrow\infty),
$$

where $\Gamma$ is the [gamma function](../../../../../Analysis/special-functions/gamma-function/gamma-function-no-zeros.md) and $n^{\alpha(u)-1}=\exp((\alpha(u)-1)\log n)$.

## Expansion

- A page, from a source that settles it, for the coefficient estimate $[w^n](1-w)^{-a}=\frac{n^{a-1}}{\Gamma(a)}\bigl(1+O(n^{-1})\bigr)$ uniformly for $a$ in a compact subset of $\mathbb C\setminus\{0,-1,-2,\ldots\}$, used with (59) in the proof of Theorem IX.11 (p. 670).
- A page, from a source that settles it, for the bound $[z^n]\bigl(B(z,u)-B(\rho,u)\bigr)C(z)^{-\alpha(u)}=O(\rho^{-n}n^{\alpha(1)-3/2})$, uniformly near $u=1$, for every real $\alpha(1)\notin\{0,-1,-2,\ldots\}$ (compare (58), p. 670).

## Depends on

- [The principal logarithm is holomorphic on the slit plane with derivative 1/z](../../../../../Analysis/special-functions/elementary-transcendental-functions/principal-logarithm-holomorphic.md)
- [The complex gamma function has no zeros away from its poles](../../../../../Analysis/special-functions/gamma-function/gamma-function-no-zeros.md)

## Proof depends on

- [Uniform coefficient transfer for power remainders](uniform-power-remainder-transfer.md)
- [Coefficient expansion of an algebraic power](../../singularity-analysis/transfer-theorems/algebraic-power-coefficients.md)

## Proof outline

The source proves the estimate inside the proof of Theorem IX.11. The term $A$ contributes coefficients that are uniformly exponentially smaller than $\rho^{-n}$, since it is holomorphic in $|z|\le r$. Writing $B(z,u)=(B(z,u)-B(\rho,u))+B(\rho,u)$, the first part is $O(z-\rho)$ uniformly in $u$, and singularity analysis with its uniformity lemma bounds its contribution by a factor $O(n^{-1/2})$ relative to the main term ((58)). For the second part, $C(z)^{-\alpha(u)}=Q(\rho)^{-\alpha(u)}(1-z/\rho)^{-\alpha(u)}(1+O(1-z/\rho))$ uniformly near $u=1$ ((59)), and the uniformity of singularity analysis gives the main term.

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, first edition, Cambridge University Press, 2009: §IX.7.1, Theorem IX.11(i), its proof and (57)–(59), printed pp. 669–670; Lemma IX.2, printed p. 668. [Author PDF](https://ac.cs.princeton.edu/home/AC.pdf).
- Flajolet and Sedgewick, [book errata](https://ac.cs.princeton.edu/errata/), p. 670: $\alpha(1)\in\mathbb R$ should be assumed.
