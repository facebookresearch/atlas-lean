# Topological entropy

- [Topological entropy of a self-map of a compact space](topological-entropy.md)
- [Topological entropy does not depend on the compatible uniformity](cover-entropy-eq-topological-entropy.md)

- [A noninvertible C¹ map with zero entropy and homological growth, as a statement](c1-self-map-with-zero-entropy-and-homological-growth.md)

## Entropy of invariant measures

The variational principle compares the topological entropy of a continuous self-map of a compact metric space with the entropies of its invariant Borel probability measures. The [Topological pressure](../topological-pressure/README.md) page states it, with both inequalities explained; the zero potential gives entropy.

## Expansive maps and generators

Let $(X,d)$ be a compact metric space and $f:X\to X$ a continuous map. Write $d^f_n(x,y)=\sup_{0\le i\le n-1}d(f^i(x),f^i(y))$. Let $N_{d^f_n}(\epsilon)$ be the least cardinality of a subset $F$ of $X$ whose open $d^f_n$-balls of radius $\epsilon$ cover $X$, and $N'_{d^f_n}(\epsilon)$ the largest cardinality of a subset whose distinct points are at $d^f_n$-distance at least $\epsilon$.

Benoist and Paulin call $f$ *expansive* if there is $\epsilon>0$ such that $\sup_{n\in\mathbb N}d(f^n(x),f^n(y))\ge\epsilon$ whenever $x\ne y$, or if $f$ is invertible and there is $\epsilon>0$ such that $\sup_{n\in\mathbb Z}d(f^n(x),f^n(y))\ge\epsilon$ whenever $x\ne y$. An open cover $\mathcal U$ of $X$ is a *generator* for $f$ if $\lim_{n\to\infty}\operatorname{diam}\bigvee_{i=0}^{n}f^{-i}\mathcal U=0$, or if $f$ is invertible and $\lim_{n\to\infty}\operatorname{diam}\bigvee_{i=-n}^{n}f^{-i}\mathcal U=0$. They note that $f$ is expansive if and only if there is $\epsilon_0>0$ such that the cover $\mathcal O_{\epsilon_0}$ of $X$ by the open balls of radius $\epsilon_0$ is a generator for $f$; such an $\epsilon_0$ is an *expansivity constant*. If $\mathcal U$ is a generator for $f$, then $h_{\rm top}(f)=h(f,\mathcal U)$ (Theorem 10.9). Consequently (Corollary 10.10), every expansive $f$ has $h_{\rm top}(f)<\infty$, and for every expansivity constant $\epsilon_0$ and every $0<\epsilon<\epsilon_0$,

$$
h_{\rm top}(f)=\lim_{n\to\infty}\frac1n\log N_{d^f_n}(\epsilon)=\limsup_{n\to\infty}\frac1n\log N'_{d^f_n}(\epsilon).
$$

Their exercise E.10.50 asks for a proof of the following: if $f$ is a homeomorphism of a compact metric space $X$ and $\mathcal U$ is an open cover of $X$ with $\lim_{n\to\infty}\operatorname{diam}\bigvee_{i=0}^{n}f^{-i}\mathcal U=0$, then $X$ is finite. Coven and Keane call a continuous map $f:X\to X$ *positively expansive* when some $\epsilon>0$ has the following property: for any two distinct points, some iterate $f^k$ with $k\ge0$ maps them more than $\epsilon$ apart. Their theorem: a compact metric space carrying an injective, continuous, positively expansive self-map has only finitely many points.

## Sources

- Y. Benoist and F. Paulin, [*Systèmes dynamiques élémentaires*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_sysdyn.pdf#page=95), §§10.1–10.3, pp. 95–99: open covers, $N_d(\epsilon)$ and $N'_d(\epsilon)$ (p. 96), $d^f_n$ (p. 97), expansive maps, generators, the remark on expansivity constants and Theorem 10.9 (p. 98), Corollary 10.10 (p. 99); [E.10.50](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_sysdyn.pdf#page=102), p. 102, with its indication on pp. 103–104.
- E. M. Coven and M. Keane, *Every compact metric space that supports a positively expansive homeomorphism is finite*, IMS Lecture Notes–Monograph Series **48** (2006), 304–305, [arXiv:math/0608257v1](https://arxiv.org/pdf/math/0608257v1): definition and Theorem on p. 304, proof on p. 305.
