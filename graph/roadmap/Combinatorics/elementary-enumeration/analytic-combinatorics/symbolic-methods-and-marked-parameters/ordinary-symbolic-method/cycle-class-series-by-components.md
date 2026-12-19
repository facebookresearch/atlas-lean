# Bivariate series of the cycles over a class

Let $(A,w)$ be a combinatorial class with no object of size zero and counting series $A(z)=\sum_{n\ge1}|A_n|z^n$. A sequence over $A$ is a finite nonempty list $\sigma=(x_1,\dots,x_\ell)$ of objects of $A$, with length $\ell(\sigma)=\ell$ and size $|\sigma|=\sum_iw(x_i)$; $S$ is the class of sequences over $A$ and $PS\subseteq S$ the class of primitive sequences, those that are not a repetition $\tau^k$ of a shorter sequence $\tau$ with $k\ge2$. A cycle over $A$ is a sequence taken up to rotation; its length and size are those of any representative, and $C$ is the class of cycles over $A$. For a class $X$ of such objects, $X(z,u)=\sum_{x\in X}z^{|x|}u^{\ell(x)}$ is its bivariate series, in $\mathbb Q[u][[z]]$ because an object of size $n$ has length at most $n$.

The bivariate series of the cycles over $A$ is

$$C(z,u)=\sum_{k\ge1}\frac{\varphi(k)}{k}\,\bigl[-\log(1-u^kA(z^k))\bigr],$$

where $\varphi$ is Euler's totient function. For a series $Y$ with zero constant coefficient, $-\log(1-Y)$ means $\sum_{j\ge1}Y^j/j$, the negative of the formal logarithm of the unit series $1-Y$. Setting $u=1$ gives the counting series of the cycle construction. This is the case $d=1$, $\xi\equiv1$ of [the ordinary marked series of cycles](../marked-generating-functions/marked-cycles.md): the class $A$ with every object marked $1$ has marked series $uA(z)$, and the mark of a cycle is its length.

**Proof route** (Appendix A.4, p. 730).

- Every sequence is a repetition $\tau^k$ of a unique primitive sequence $\tau$ ([primitive roots of sequences](primitive-sequence-roots.md), from the [unique primitive root of a word](../../../../../TheoryOfComputation/decision-procedures/word-equation-algorithms/systems-of-equations/unique-primitive-root.md)). A rotation of $\tau^k$ is the $k$-th power of a rotation of $\tau$, and rotations of primitive sequences are primitive, so the cycle of $\tau^k$ depends only on the cycle of $\tau$. The map (primitive cycle, $k$) $\mapsto$ the cycle of $\tau^k$ is a bijection onto the cycles, injective by the uniqueness of the primitive root, and it multiplies size and length by $k$. Hence $C(z,u)=\sum_{k\ge1}PC(z^k,u^k)$.
- Insert the formula of [the primitive cycles](primitive-cycle-series.md) and collect the terms with $kd=n$: $C(z,u)=\sum_{n\ge1}\bigl(\sum_{d\mid n}\mu(d)/d\bigr)\bigl[-\log(1-u^nA(z^n))\bigr]$.
- Totient: take $f=\mu$ in the [totient-weighted divisor sum identity](../../../necklaces-over-a-group-with-identity-product/sum-div-mul-eq-sum-totient-mul.md). Then $g(d)=\sum_{e\mid d}\mu(e)$ is $1$ for $d=1$ and $0$ otherwise (Mathlib's `ArithmeticFunction.moebius_mul_coe_zeta`), so $\sum_{d\mid k}(k/d)\mu(d)=\sum_{d\mid k}\varphi(k/d)g(d)=\varphi(k)$, that is, $\sum_{d\mid k}\mu(d)/d=\varphi(k)/k$.
- Formal summability: $u^kA(z^k)$ has $z$-order at least $k$, so the $k$-th term of each sum has $z$-order at least $k$ and the regroupings above are coefficientwise finite.

## Depends on

- [Combinatorial class](combinatorial-class.md)
- [Cycle construction for unlabelled classes](cycle-construction.md)
- [Ordinary generating function of a marked class](../marked-generating-functions/ordinary-marked-series.md)
- [Euler’s totient function](../../../../../NumberTheory/arithmetic-functions/divisor-totient-functions/euler-totient.md)
- [Formal logarithm of a series](../../../../../RingTheory/formal-power-series/formal-logarithm-of-a-series.md)

## Proof depends on

- [Bivariate series of the primitive cycles over a class](primitive-cycle-series.md)
- [Primitive roots of the sequences over a class](primitive-sequence-roots.md)
- [Unique primitive root of a word](../../../../../TheoryOfComputation/decision-procedures/word-equation-algorithms/systems-of-equations/unique-primitive-root.md)
- [Primitivity via distinct rotations](../../../../combinatorics-on-words/finite-words/lyndon-and-primitive-words/is-primitive-word-iff-nodup-cyclic-permu.md), for "rotations of primitive sequences are primitive"
- [Totient-weighted divisor sum identity](../../../necklaces-over-a-group-with-identity-product/sum-div-mul-eq-sum-totient-mul.md), for $\sum_{d\mid k}\mu(d)/d=\varphi(k)/k$

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [Appendix A.4, pp. 729–730, last two displays and Eq. (10) (every cycle is a repetition of a unique primitive cycle, $C(z,u)=\sum_k PC(z^k,u^k)$, and the arithmetical identity $\sum_{d\mid k}\mu(d)/d=\varphi(k)/k$)](https://ac.cs.princeton.edu/home/AC.pdf), read in the authors' PDF dated 2008-10-03.
- Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [`ArithmeticFunction.moebius_mul_coe_zeta`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/ArithmeticFunction/Moebius.lean#L176) (the Möbius function convolved with the constant function $1$ is the identity of the convolution).
