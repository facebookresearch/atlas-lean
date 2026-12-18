# Uniform coefficient estimate under a variable singular exponent

Let $0<\rho<r$ and $\epsilon>0$. Let $A(z,u)$ and $B(z,u)$ be holomorphic on a neighbourhood of the closed polydisc $|z|\le r$, $|u-1|\le\epsilon$, let $\alpha(u)$ be holomorphic on a neighbourhood of $|u-1|\le\epsilon$ with $\alpha(1)\in\mathbb R\setminus\{0,-1,-2,\ldots\}$, and let $C(z)$ be holomorphic on a neighbourhood of $|z|\le r$ with exactly one zero there, a simple zero at $\rho$, and $B(\rho,1)\ne0$. Write $C(z)=(1-z/\rho)Q(z)$, with $Q$ holomorphic and zero-free on $|z|\le r$, so that $Q(\rho)=-\rho C'(\rho)$. Fix a holomorphic logarithm of $Q$ on that disc, and for $z$ off the segment $[\rho,r]$ set

$$
F(z,u)=A(z,u)+B(z,u)\,(1-z/\rho)^{-\alpha(u)}Q(z)^{-\alpha(u)},
$$

with the [principal power](../../../../../Analysis/special-functions/elementary-transcendental-functions/exponential-and-logarithmic-functions/principal-logarithm-holomorphic.md) of $1-z/\rho$ and the fixed logarithm for the powers of $Q$.

**Lemma.** There is $\epsilon'\in(0,\epsilon]$ such that, uniformly for $|u-1|\le\epsilon'$, the Taylor coefficients of $F(\cdot,u)$ at $0$ satisfy

$$
[z^n]F(z,u)=\frac{B(\rho,u)\,Q(\rho)^{-\alpha(u)}}{\Gamma(\alpha(u))}\,\rho^{-n}n^{\alpha(u)-1}\bigl(1+O(n^{-1/2})\bigr)\qquad(n\longrightarrow\infty),
$$

where $\Gamma$ is the [gamma function](../../../../../Analysis/special-functions/gamma-function/gamma-function-no-zeros.md) and $n^{\alpha(u)-1}=\exp((\alpha(u)-1)\log n)$.

## Expansion

- A page, from a source that settles it, for the coefficient estimate $[w^n](1-w)^{-a}=\frac{n^{a-1}}{\Gamma(a)}\bigl(1+O(n^{-1})\bigr)$ uniformly for $a$ in a compact subset of $\mathbb C\setminus\{0,-1,-2,\ldots\}$, used with (59) in the proof of Theorem IX.11 (p. 670).
- A page, from a source that settles it, for the uniform remainder estimate $[z^n]\bigl(B(z,u)Q(z)^{-\alpha(u)}-B(\rho,u)Q(\rho)^{-\alpha(u)}\bigr)(1-z/\rho)^{-\alpha(u)}=O\bigl(\rho^{-n}n^{\operatorname{Re}\alpha(u)-3/2}\bigr)$, uniformly for $|u-1|\le\epsilon'$ once $\epsilon'$ is small enough. It is stated relative to the main term, whose size is $|n^{\alpha(u)-1}|=n^{\operatorname{Re}\alpha(u)-1}$, and covers both remainders in the proof of Theorem IX.11 (p. 670): the one from $B(z,u)-B(\rho,u)$ ((58)) and the one from the factor $1+O(1-z/\rho)$ in (59). The bracket is $(1-z/\rho)$ times a function holomorphic on the polydisc, so the estimate is the [uniform coefficient transfer for power remainders](uniform-power-remainder-transfer.md) applied with exponent $\alpha(u)-1$ on a disc where $\operatorname{Re}\alpha$ varies by less than $1/2$.

## Depends on

- [The principal logarithm is holomorphic on the slit plane with derivative 1/z](../../../../../Analysis/special-functions/elementary-transcendental-functions/exponential-and-logarithmic-functions/principal-logarithm-holomorphic.md)
- [The complex gamma function has no zeros away from its poles](../../../../../Analysis/special-functions/gamma-function/gamma-function-no-zeros.md)

## Proof depends on

- [Uniform coefficient transfer for power remainders](uniform-power-remainder-transfer.md)
- [Coefficient expansion of an algebraic power](../../singularity-analysis/transfer-theorems/algebraic-power-coefficients.md)

## Proof outline

The source proves the estimate inside the proof of Theorem IX.11. The term $A$ contributes coefficients that are uniformly exponentially smaller than $\rho^{-n}$, since it is holomorphic in $|z|\le r$. The rest of $F$ is the main part $B(\rho,u)Q(\rho)^{-\alpha(u)}(1-z/\rho)^{-\alpha(u)}$ plus the remainder $\bigl(B(z,u)Q(z)^{-\alpha(u)}-B(\rho,u)Q(\rho)^{-\alpha(u)}\bigr)(1-z/\rho)^{-\alpha(u)}$. The coefficient estimate for $(1-w)^{-a}$ with $w=z/\rho$, uniform in $a=\alpha(u)$, gives the coefficients of the main part. The source bounds the remainder in two steps, the part from $B(z,u)-B(\rho,u)=O(z-\rho)$ by singularity analysis and its uniformity lemma ((58)) and the part from the factor $1+O(1-z/\rho)$ of (59). Its bound (58), $O(\rho^{-n}n^{A-2})$ with $A$ a bound for $|\alpha(u)|$, assumes $A<\alpha(1)+1/2$, which is possible only when $\alpha(1)>-1/4$ since $A\ge|\alpha(1)|$; even then it is small only relative to $n^{\alpha(1)-1}$, the size of the main term at $u=1$. The relative error $O(n^{-1/2})$ uniformly near $u=1$ needs the uniform remainder estimate of the Expansion, which is relative to $|n^{\alpha(u)-1}|$ and covers both parts.

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, first edition, Cambridge University Press, 2009: §IX.7.1, Theorem IX.11(i), its proof and (57)–(59), printed pp. 669–670; Lemma IX.2, printed p. 668; §VI.2, Theorem VI.1 and its proof, printed pp. 381–384. [Author PDF](https://ac.cs.princeton.edu/home/AC.pdf).
- Flajolet and Sedgewick, [book errata](https://ac.cs.princeton.edu/errata/), p. 670: $\alpha(1)\in\mathbb R$ should be assumed.
