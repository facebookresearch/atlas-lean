# Menger (d+3)-Point Embedding Theorem

A semimetric space embeds isometrically in $\mathbb{R}^d$ exactly when each of its subsets of at most $d+3$ points does, so five-point checks suffice for three-dimensional molecular distance data; the number $d+3$ cannot be lowered to $d+2$.

Let $(S,\delta)$ be a semimetric space of arbitrary cardinality, so $\delta(x,y)=\delta(y,x)\ge 0$ with equality if and only if $x=y$, and let $d\ge 1$. An isometric embedding of $S$ in $\mathbb{R}^d$ is a map $\iota:S\to\mathbb{R}^d$ with $\|\iota(x)-\iota(y)\|=\delta(x,y)$ for all $x,y\in S$.

**Theorem.**

1. $S$ embeds isometrically in $\mathbb{R}^d$ if and only if every subset $T\subseteq S$ with $|T|\le d+3$ embeds isometrically in $\mathbb{R}^d$. This covers in particular finite and separable spaces.
2. For every $d\ge 1$ there is a semimetric space with $d+3$ points that does not embed in $\mathbb{R}^d$ although each of its subsets with $d+2$ points does. For $d=1$ one may take four points $a,b,c,e$ with $\delta(a,b)=\delta(b,c)=\delta(c,e)=\delta(e,a)=1$ and $\delta(a,c)=\delta(b,e)=2$.

## Context

Menger's theorem bounds how many points must be checked to certify that distance data are Euclidean in a given dimension; for molecular conformations in three-space, consistency of all five-atom subsets guarantees a global embedding.

## Depends on

None.

## Proof depends on

- [Menger Cayley-Menger Criterion for Euclidean Embeddability](menger-cayley-menger-embedding.md)

## Expansion

For part 1, choose $r$ maximal such that some $(r+1)$-point subset $\{p_0,\dots,p_r\}$ embeds as a nondegenerate $r$-simplex; every such subset has at most $d+3$ points and embeds in $\mathbb{R}^d$, so $r\le d$. For any $x\in S$ the set $\{p_0,\dots,p_r,x\}$ has at most $d+2$ points, so it embeds, and maximality forces its Cayley-Menger determinant to vanish; any $\{p_0,\dots,p_r,x,y\}$ has at most $d+3$ points and embeds, so its determinant vanishes too. The Cayley-Menger criterion, applied pointwise, then places every point uniquely in the affine span of the simplex and shows all pairwise distances are realized, giving a global embedding without any countability assumption. For part 2 with $d=1$, each triple is collinear with a midpoint, but $b$ and $e$ would both be the midpoint of $a$ and $c$, contradicting $\delta(b,e)=2$; the general case uses Blumenthal's pseudo-Euclidean configurations. Needed sub-lemmas: the Cayley-Menger criterion and its uniqueness clause, and existence of the pseudo-Euclidean $(d+3)$-point examples.

## Sources

- [K. Menger, Untersuchungen ueber allgemeine Metrik, Mathematische Annalen 100 (1928) 75-163](https://doi.org/10.1007/BF01448840)
- [L. M. Blumenthal, Theory and Applications of Distance Geometry, Clarendon Press, Oxford (1953), Thm. 38.1](https://archive.org/details/theoryapplicatio0000blum)
