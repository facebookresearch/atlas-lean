# Ext groups of a finite group scheme into the multiplicative group

This node is still to be broken down. Let $k$ be a perfect field, $k^s$ a separable closure,
$G = \operatorname{Gal}(k^s/k)$, and $N$ a finite commutative group scheme over $k$ of order prime to the characteristic
of $k$. Then, for all $r$,

$$\operatorname{Ext}^r_k(N, \mathbb{G}_m) \cong \operatorname{Ext}^r_G(N(k^s), k^{s\times}),$$

where the left side is formed in the category $\mathrm{Gp}_k$ of commutative algebraic group schemes over $k$
([Ext groups of commutative algebraic groups](ext-groups-of-commutative-algebraic-groups.md)) and the right side in
the category of discrete $G$-modules
([Ext groups of discrete modules](../../RepresentationTheory/group-cohomology/profinite-group-cohomology/discrete-coefficients/ext-groups-of-discrete-modules.md)).

## Expansion

A good expansion has pages for:

- the description of $\operatorname{Hom}_{k^s}(N, \mathbb{G}_m)$ by the homomorphisms $N(k^s) \to k^{s\times}$, and the vanishing
  $\operatorname{Ext}^s_{k^s}(N, \mathbb{G}_m) = 0$ for $s > 0$, which Milne takes from the table of Oort, 1966, p. II 14-2;
- the spectral sequence $H^r(G, \operatorname{Ext}^s_{k^s}(A, B)) \Rightarrow \operatorname{Ext}^{r+s}_k(A, B)$ for objects $A$, $B$ of
  $\mathrm{Gp}_k$ over a perfect field $k$ (Milne, Proposition I.0.17, whose proof Milne refers to Milne, 1970a), which
  with these facts gives $\operatorname{Ext}^r_k(N, \mathbb{G}_m) = H^r(G, \operatorname{Hom}(N(k^s), k^{s\times}))$;
- the identification of $H^r(G, \operatorname{Hom}(N(k^s), k^{s\times}))$ with $\operatorname{Ext}^r_G(N(k^s), k^{s\times})$
  through the spectral sequence of Milne's Example I.0.8.

## Depends on

- [Ext groups of commutative algebraic groups](ext-groups-of-commutative-algebraic-groups.md), for $\mathrm{Gp}_k$ and $\operatorname{Ext}^r_k$
- [Ext groups of discrete modules](../../RepresentationTheory/group-cohomology/profinite-group-cohomology/discrete-coefficients/ext-groups-of-discrete-modules.md), for $\operatorname{Ext}^r_G$

## Sources

- J. S. Milne, *Arithmetic Duality Theorems*, 2nd ed., 2006, <https://www.jmilne.org/math/Books/ADTnot.pdf>:
  Chapter I, §0, Corollary 0.18, p. 12 (for perfect $k$ and a finite group scheme $N$ over $k$ of order prime to
  $\operatorname{char}(k)$, an isomorphism $\operatorname{Ext}^r_k(N, \mathbb{G}_m) \simeq \operatorname{Ext}^r_G(N(k^s), k^{s\times})$ for all $r$),
  with its proof and Proposition 0.17, p. 12, and Example 0.8, p. 7; Notations and Conventions, p. viii, that all group schemes are commutative.
  Page numbers are those of the electronic version at that address (SHA-256
  2c6195ec76a974f3f336c77cb71cc3845b018aad2d43136716b3477a3bc5fb31), whose version history ends with the entry of
  1 July 2006 (minor corrections and reformatting for reprinting); the BookSurge paperback was not read.
