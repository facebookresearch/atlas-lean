# Finitely many branch points in characteristic zero

Let $k$ be a field of characteristic $0$, and let $f \colon X \to Y$ be a finite morphism of
curves over $k$, that is, of $k$-schemes that are proper, smooth of relative dimension $1$ and
geometrically irreducible. Then there is a finite set $B$ of closed points of
$Y$ such that $f$ is unramified over $Y \setminus B$, that is, the restriction $f^{-1}(Y \setminus
B) \to Y \setminus B$ is unramified.

## Depends on

- [Smooth morphisms of schemes](../../../schemes-and-morphisms/smooth-morphisms/smooth-morphism-of-schemes.md)

## Proof depends on

- [Characteristic of a field](../../../../FieldTheory/extensions-and-closure/algebraic-extensions-and-degree/characteristic-and-prime-subfield.md)
- [Separability of irreducibles in characteristic zero](../../../../FieldTheory/extensions-and-closure/separable-contraction-of-irreducible-polynomials/irreducibles-in-characteristic-zero.md)
- [Perfect field](../../../../FieldTheory/extensions-and-closure/separable-contraction-of-irreducible-polynomials/perfect-field.md)
- [Separability of algebraic extensions of a perfect field](../../../../FieldTheory/extensions-and-closure/separable-contraction-of-irreducible-polynomials/algebraic-extensions-of-perfect-fields.md)
- [Generic unramifiedness, étaleness, and separability](generic-unramifiedness-etaleness-and-separability.md)
- [Curve over a field](curve-over-a-field.md)

## Expansion

- Prove that a finite morphism $f\colon X\to Y$ of curves over $k$ is nonconstant (stated without proof in Vakil, 2025, Definition 21.4.1, p. 617).
- Prove that a proper closed subset of an irreducible one-dimensional Noetherian scheme is a finite set of closed points (used without proof in Vakil, 2025, §21.4, pp. 617–618).
- Prove that a morphism of schemes is finite if and only if it is affine and proper (The Stacks project authors, 2026, Tag 01WN).
- Prove that proper morphisms of schemes are closed (The Stacks project authors, 2026, Tag 01W1).
- Prove that if $U\subseteq X$ is a nonempty open subscheme on which $f$ is unramified and $B=f(X\setminus U)$, then $f^{-1}(Y\setminus B)\subseteq U$ and $f^{-1}(Y\setminus B)\to Y\setminus B$ is unramified (not covered in Vakil, 2025, §21.4, pp. 617–618).
- Prove that a $k$-scheme that is proper, smooth of relative dimension $1$ and geometrically irreducible is a [curve over $k$](curve-over-a-field.md) (not covered in The Stacks project authors, 2026, Tag 0A23).
- Prove that the extension $k(X)/k(Y)$ is separable, because $k(Y)$ has characteristic $0$ ([Separability of algebraic extensions of a perfect field](../../../../FieldTheory/extensions-and-closure/separable-contraction-of-irreducible-polynomials/algebraic-extensions-of-perfect-fields.md)).
- Prove that there is a nonempty open $U\subseteq X$ on which $f$ is unramified ([Generic unramifiedness, étaleness, and separability](generic-unramifiedness-etaleness-and-separability.md)).
- Define a morphism $f\colon X\to Y$ of schemes to be *finite* if for every affine open subset $\operatorname{Spec}B$ of $Y$, the preimage $f^{-1}(\operatorname{Spec}B)$ is the spectrum of a finite $B$-algebra (Vakil, 2025, §8.3.5, p. 238).
- Define a morphism of schemes to be *proper* if it is separated, of finite type and universally closed (Vakil, 2025, Definition 11.4.1, p. 325).
- Define a $k$-scheme $X$ to be *geometrically irreducible* if for every algebraically closed field $K$ containing $k$, the fiber $X\times_{\operatorname{Spec}k}\operatorname{Spec}K$ of the structure morphism is irreducible (Vakil, 2025, §10.5.2, pp. 293–294).
- Define a point $p$ of a scheme to be *closed* if $\{p\}$ is a closed subset (Vakil, 2025, Definition 3.6.8, p. 121).
- Define a morphism $f\colon X\to Y$ of schemes to be *unramified* if it is locally of finite type and its sheaf of relative differentials $\Omega_{X/Y}$ is zero (Vakil, 2025, §21.7, p. 632).

## Sources

- The Stacks project, Lemma 53.12.1 (Tag 0C1C), <https://stacks.math.columbia.edu/tag/0C1C>.
- R. Vakil, *The Rising Sea: Foundations of Algebraic Geometry*, draft of October 21, 2025, <https://math.stanford.edu/~vakil/216blog/FOAGoct2125public.pdf>, §21.4, pp. 617–618: for a generically separable morphism of smooth varieties of
  the same dimension, "We call the locus of non-smoothness (in $X$) the ramification locus, and its
  image (in $Y$) the branch locus", and "Suppose now that $X$ and $Y$ are dimension 1. Then the
  ramification locus is a finite set (ramification points) of $X$, and the branch locus is a finite
  set (branch points) of $Y$"; Definition 21.4.1: "finite morphisms of integral schemes are
  automatically separable in characteristic 0".
- B. Köck, *Belyi's theorem revisited*, Beitr. Algebra Geom. 45 (2004), no. 1, 253–265, <https://www.emis.de/ft/11086>, proof of Theorem 3.3, p. 262, where the critical values of the chosen morphism
  form the finite set to which Lemma 3.5 is applied.
- R. Vakil, *The Rising Sea: Foundations of Algebraic Geometry*, draft of October 21, 2025, Definition 3.6.8, p. 121; §8.3.5, p. 238; §10.5.2, pp. 293–294; Definition 11.4.1, p. 325; §21.7, p. 632.
- The Stacks project, Morphisms of Schemes, Lemma 29.45.11 (Tag 01WN) and Definition 29.42.1 (Tag 01W1), and Varieties, Definition 33.43.1 (Tag 0A23), <https://stacks.math.columbia.edu/tag/01WN>, <https://stacks.math.columbia.edu/tag/01W1>, <https://stacks.math.columbia.edu/tag/0A23>, pinned at commit cc65210074bb683131f64e0961288688f7791920.
