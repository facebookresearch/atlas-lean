# Waldhausen approximation

Let $F:\mathcal A\to\mathcal B$ be an exact functor between small saturated Waldhausen categories. Assume that $F$ detects weak equivalences and that $\mathcal A$ has a cylinder functor satisfying the cylinder axiom. For every morphism $u: F(a)\to b$, assume that there are a morphism $g: a\to a'$ in $\mathcal A$ and a weak equivalence $v: F(a')\to b$ with $u=v\circ F(g)$. Then $K(F): K(\mathcal A)\to K(\mathcal B)$ is an equivalence of connective spectra.

## Proof sketch

Factoring $g$ through its mapping cylinder makes its first leg a cofibration; the cylinder projection to $a'$ is a weak equivalence, which $F$ preserves. The approximation condition is inherited by $S_nF$. The comma category of $wF$ over $b$ has objects weak equivalences $F(a)\to b$, not arrows in the reverse direction. The finite-diagram argument of Waldhausen proves these comma nerves weakly contractible; Weibel recalls the cone step and refers to Waldhausen for constructing the cones on nonsingular finite subcomplexes. Ordinary Quillen Theorem A then gives the equivalence on weak-equivalence nerves. Equivalently, apply Higher Quillen Theorem A to the opposite nerves, so its slice arrows point from $b$ to the image there. Realization gives the $K$-space equivalence, and the same argument for the iterated $S$-constructions gives the equivalence of connective spectra.

## Depends on

- [The Waldhausen K-theory spectrum](waldhausen-k-theory-spectrum.md)

## Proof depends on

- [Higher Quillen Theorem A](../../../adjunctions-and-kan-extensions/infinity-kan-extensions/higher-quillen-theorem-a.md)
- [Geometric realization of a simplicial object](../../infinity-category-theory/functors-and-equivalences/functors-and-adjunctions/simplicial-geometric-realization.md)

## Sources

- C. A. Weibel, *The K-book: An introduction to algebraic K-theory*, Graduate Studies in Mathematics 145, AMS, 2013 — [source edition](https://sites.math.rutgers.edu/~weibel/Kbook/Kbook.pdf), Chapter V, §2, condition (App), Theorem 2.4, Proposition 2.4.1 and Exercise 2.1; Chapter IV, §8, for the spectrum construction.
- F. Waldhausen, *Algebraic K-theory of spaces*, in *Algebraic and Geometric Topology*, Lecture Notes in Mathematics 1126, Springer, 1985, pp. 318–419, §1.6, Theorem 1.6.7 and its proof.
