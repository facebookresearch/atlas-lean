# Moriwaki's arithmetic Nakai–Moishezon criterion

**Theorem (Moriwaki, Corollary 5.1).** Let $X$ be an integral scheme projective and flat over $\operatorname{Spec}\mathbb Z$. Let $L$ be a line bundle nef on every fibre of $X\to\operatorname{Spec}\mathbb Z$: its restriction has nonnegative degree on every integral curve in each fibre, including the generic fibre. Write $X_{\mathbb C}$ and $L_{\mathbb C}$ for the base changes to $\mathbb C$. Let $h$ be a continuous hermitian metric on $L_{\mathbb C}$ over $X(\mathbb C)$, invariant under complex conjugation. Assume that $h$ is semipositive: for every local holomorphic frame $e$ over an open set $U\subset X(\mathbb C)$, the weight $-\log h(e,e)$ is plurisubharmonic on $U$. This means that each point of $U$ has a neighborhood admitting a closed complex analytic embedding into an open subset of some $\mathbb C^N$, under which the weight is the restriction of a plurisubharmonic function on that ambient open set.

Write $\bar L=(L,h)$ and assume that

$$
\widehat{\deg}\bigl(\widehat c_1(\bar L|_Y)^{\dim Y}\bigr)>0
$$

for every integral closed subscheme $Y$ of $X$ that dominates $\operatorname{Spec}\mathbb Z$, with $\dim Y$ its absolute dimension. For any line bundle $M$ on $X$ with a continuous conjugation-invariant hermitian metric $k$, and for every sufficiently large integer $n$, the $\mathbb Z$-module $H^0(X,L^{\otimes n}\otimes M)$ has a basis of strictly small sections: each basis section $s$ satisfies $\|s\|_{\sup}<1$, where

$$
\|s\|_{\sup}=\sup_{x\in X(\mathbb C)}\sqrt{(h^{\otimes n}\otimes k)(s,s)(x)}.
$$

The generic fibre need not be smooth.

## Proof sketch

In the proof of Corollary 5.1, the positive top intersection gives arithmetic bigness of $\bar L|_Y$ on each horizontal integral closed subscheme $Y$, hence a nonzero section of $H^0(Y,L^{\otimes n_0}|_Y)$ with sup norm strictly less than $1$ for a sufficiently large integer $n_0$. Each integral subvariety of the generic fibre has such a $Y$ as its closure. The underlying bundle on that subvariety is big and nef, so its top algebraic degree is positive. Nakai–Moishezon therefore gives ampleness on the generic fibre.

In particular, $L_{\mathbb C}$ is ample and thus semiample. By Moriwaki's Theorem 0.2, $(L_{\mathbb C},h)$ is semiample metrized: for every $\varepsilon>0$ there is a positive integer $m$ such that every $x\in X(\mathbb C)$ admits a nonzero section $s\in H^0(X_{\mathbb C},L_{\mathbb C}^{\otimes m})$ with

$$
\sup_{w\in X(\mathbb C)} h^{\otimes m}(s,s)(w) \le e^{\varepsilon m} h^{\otimes m}(s,s)(x).
$$

The strictly small sections on the horizontal closures and this metric estimate supply the inputs to Zhang's Theorem (4.2) basis argument, which Moriwaki uses to obtain the asserted basis.

## Depends on

- [Arithmetic varieties and hermitian vector bundles](../../arithmetic-intersection-theory/arithmetic-variety.md)
- [Arithmetic degree and arithmetic intersection numbers](../../arithmetic-intersection-theory/arithmetic-intersection-numbers.md), for the degree and intersection notation

## Proof depends on

- [Extension of small sections and bases of small sections](../bases-of-strictly-small-sections.md), for Zhang's basis argument

## Sources

- A. Moriwaki, “Semiample invertible sheaves with semipositive continuous hermitian metrics,” Algebra Number Theory 9 (2015), 503–509, <https://doi.org/10.2140/ant.2015.9.503>: Corollary 5.1 and its proof, pp. 508–509. In [arXiv:1409.8533v2](https://arxiv.org/abs/1409.8533v2), see §5, p. 6, for the corollary and its proof, and the introduction and §1, pp. 1–2, for semipositivity and Theorem 0.2.
