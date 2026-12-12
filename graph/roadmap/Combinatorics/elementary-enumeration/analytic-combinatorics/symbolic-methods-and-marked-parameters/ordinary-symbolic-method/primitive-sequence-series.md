# Bivariate series of the primitive sequences over a class

Let $(A,w)$ be a combinatorial class with no object of size zero and counting series $A(z)=\sum_{n\ge1}|A_n|z^n$. A sequence over $A$ is a finite nonempty list $\sigma=(x_1,\dots,x_\ell)$ of objects of $A$, with length $\ell(\sigma)=\ell$ and size $|\sigma|=\sum_iw(x_i)$; $S$ is the class of sequences over $A$ and $PS\subseteq S$ the class of primitive sequences, those that are not a repetition $\tau^k$ of a shorter sequence $\tau$ with $k\ge2$. A cycle over $A$ is a sequence taken up to rotation; its length and size are those of any representative, and $C$ is the class of cycles over $A$. For a class $X$ of such objects, $X(z,u)=\sum_{x\in X}z^{|x|}u^{\ell(x)}$ is its bivariate series, in $\mathbb Q[u][[z]]$ because an object of size $n$ has length at most $n$.

The bivariate series of the primitive sequences over $A$ is

$$PS(z,u)=\sum_{k\ge1}\mu(k)\,S(z^k,u^k)=\sum_{k\ge1}\mu(k)\,\frac{u^kA(z^k)}{1-u^kA(z^k)},$$

where $\mu$ is the Möbius function.

**Proof route** (Appendix A.4, p. 730).

- From [the primitive roots of sequences](primitive-sequence-roots.md), $[z^nu^\ell]S(z,u)=\sum_{k\mid\gcd(n,\ell)}[z^{n/k}u^{\ell/k}]PS(z,u)$.
- Hence $[z^nu^\ell]\sum_k\mu(k)S(z^k,u^k)=\sum_{m\mid\gcd(n,\ell)}\bigl(\sum_{k\mid m}\mu(k)\bigr)[z^{n/m}u^{\ell/m}]PS(z,u)$, and $\sum_{k\mid m}\mu(k)$ is $1$ for $m=1$ and $0$ otherwise (Mathlib's `ArithmeticFunction.moebius_mul_coe_zeta`); this leaves $[z^nu^\ell]PS(z,u)$.
- The closed form of $S(z^k,u^k)$ is the one of [the primitive roots page](primitive-sequence-roots.md) with $(z,u)$ replaced by $(z^k,u^k)$.
- Formal summability: $S(z^k,u^k)$ has $z$-order at least $k$, so the $k$-th term of the sum has $z$-order at least $k$.

## Depends on

- [Combinatorial class](combinatorial-class.md)
- [Sequence construction for unlabelled classes](sequence-construction.md)
- [Primitive word](../../../../combinatorics-on-words/finite-words/lyndon-and-primitive-words/is-primitive-word.md)
- [Ordinary generating function of a marked class](../marked-generating-functions/ordinary-marked-series.md)

## Proof depends on

- [Primitive roots of the sequences over a class](primitive-sequence-roots.md)
- [Möbius inversion formula for divisor sums](../../../../../NumberTheory/arithmetic-functions/multiplicative-functions/m-bius-inversion-for-arithmetic-functions/mobius-inversion.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [Appendix A.4, p. 730 (Möbius inversion, Equation (3), p. 722, applied to $S(z,u)=\sum_{k\ge1}PS(z^k,u^k)$ gives $PS(z,u)=\sum_{k\ge1}\mu(k)S(z^k,u^k)$)](https://ac.cs.princeton.edu/home/AC.pdf), read in the authors' PDF dated 2008-10-03.
- Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [`ArithmeticFunction.moebius_mul_coe_zeta`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/ArithmeticFunction/Moebius.lean#L176) (the Möbius function convolved with the constant function $1$ is the identity of the convolution).
