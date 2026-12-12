# Optimal Distortion of Embedding Negative-Type (l_2^2) Metrics into l_1

What is the order of growth of $c_1(n)$, the largest $\ell_1$ distortion needed for an $n$-point metric of negative type? In particular, is $c_1(n)=O(\sqrt{\log n})$, which would match the known lower bound?

**Question.** A finite metric space $(X,d)$ is of negative type if there is a map $f:X\to\ell_2$ with $d(x,y)=\lVert f(x)-f(y)\rVert_2^2$ for all $x,y\in X$. For an injective map $F$ from $X$ into $L_1$ write

$$
\operatorname{dist}(F)=\sup_{x\ne y}\frac{\lVert F(x)-F(y)\rVert_1}{d(x,y)}\cdot\sup_{x\ne y}\frac{d(x,y)}{\lVert F(x)-F(y)\rVert_1},
$$

let $c_1(X,d)$ be the infimum of $\operatorname{dist}(F)$ over all such $F$ (for finite $X$ one may take $F$ into $\ell_1^N$ with $N$ finite), and for $n\ge 2$ let

$$
c_1(n)=\max\{c_1(X,d): |X|=n,\ (X,d)\text{ a metric of negative type}\}.
$$

Determine $c_1(n)$ up to constant factors as $n\to\infty$. The known bounds are $\sqrt{\log n}\lesssim c_1(n)\lesssim\sqrt{\log n}\,\log\log n$, so the question is whether the factor $\log\log n$ in the upper bound can be removed, or whether some negative-type metrics need distortion $\omega(\sqrt{\log n})$.

## Depends on

- [Negative Type](../../../../TheoryOfComputation/np-completeness/graph-coloring-and-partitioning/graph-partitioning-and-balanced-cuts/negative-type.md)

## Proof depends on

None.

## What would settle it

A proof that every $n$-point metric of negative type embeds into $\ell_1$ with distortion $O(\sqrt{\log n})$ settles it, showing $c_1(n)=\Theta(\sqrt{\log n})$. A family of $n$-point negative-type metrics whose $\ell_1$ distortion is $\omega(\sqrt{\log n})$, for example of order $\sqrt{\log n}\,\log\log n$, settles it the other way. Since upper bounds on $c_1(n)$ bound the integrality gap of the Goemans–Linial semidefinite relaxation of Sparsest Cut with general demands, and the known lower bound is proved through that gap, either outcome also fixes that integrality gap up to the same factors.

## Status

As of 2026-12-12, the cited sources pose this as an open question in the versions cited; this page does not certify its present status. Bourgain's theorem gives $c_1(n)=O(\log n)$ for all finite metrics (see [Bourgain's embedding](../johnson-lindenstrauss-optimality-and-metric-embeddings/bourgain-embedding-and-expander-lower-bound.md)). Building on the structure theorem of Arora, Rao and Vazirani, Arora, Lee and Naor prove $c_1(n)=O(\sqrt{\log n}\,\log\log n)$. Earlier lower bounds of order $(\log\log n)^{c}$ (Khot and Vishnoi) and $(\log n)^{c}$ for a constant $c>0$ were improved by Naor and Young, who show through the five-dimensional Heisenberg group that $c_1(n)\ge c\sqrt{\log n}$ for a universal constant $c>0$.

## Sources

- S. Arora, J. R. Lee and A. Naor, "Euclidean distortion and the Sparsest Cut", *Journal of the American Mathematical Society* 21(1) (2008); [arXiv:math/0508154v1](https://arxiv.org/abs/math/0508154v1).
- A. Naor and R. Young, "Vertical perimeter versus horizontal perimeter", *Annals of Mathematics* 188(1) (2018), [journal page](https://annals.math.princeton.edu/2018/188-1/p04).
- A. Naor and R. Young, "The integrality gap of the Goemans–Linial SDP relaxation for Sparsest Cut is at least a constant multiple of $\sqrt{\log n}$", STOC 2017, [arXiv:1704.01200v1](https://arxiv.org/abs/1704.01200v1).
- S. Arora, S. Rao and U. Vazirani, "Expander flows, geometric embeddings and graph partitioning", *Journal of the ACM* 56(2) (2009).
- S. Khot and N. K. Vishnoi, "The Unique Games Conjecture, integrality gap for cut problems and embeddability of negative-type metrics into $\ell_1$", *Journal of the ACM* 62(1) (2015).
