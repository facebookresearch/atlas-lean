# Topological entropy

- [Topological entropy of a self-map of a compact space](topological-entropy.md)
- [Topological entropy does not depend on the compatible uniformity](cover-entropy-eq-topological-entropy.md)

- [A noninvertible C¹ map with zero entropy and homological growth, as a statement](c1-self-map-with-zero-entropy-and-homological-growth.md)

## Entropy of invariant measures

The variational principle compares the topological entropy of a continuous self-map of a compact metric space with the entropies of its invariant Borel probability measures. The [Topological pressure](../topological-pressure/README.md) page states it, with both inequalities explained; the zero potential gives entropy.

## What a finite window detects

Let $(X,d)$ be a compact metric space and $f:X\to X$ a continuous map. Write $d^f_n(x,y)=\sup_{0\le i\le n-1}d(f^i(x),f^i(y))$. Let $N_{d^f_n}(\epsilon)$ be the least cardinality of a subset $F$ of $X$ whose open $d^f_n$-balls of radius $\epsilon$ cover $X$, and $N'_{d^f_n}(\epsilon)$ the largest cardinality of a subset whose distinct points are at $d^f_n$-distance at least $\epsilon$.

Benoist and Paulin call $f$ *expansive* if there is $\epsilon>0$ such that $\sup_{n\in\mathbb N}d(f^n(x),f^n(y))\ge\epsilon$ whenever $x\ne y$, or if $f$ is invertible and there is $\epsilon>0$ such that $\sup_{n\in\mathbb Z}d(f^n(x),f^n(y))\ge\epsilon$ whenever $x\ne y$. An open cover $\mathcal U$ of $X$ is a *generator* for $f$ if $\lim_{n\to\infty}\operatorname{diam}\bigvee_{i=0}^{n}f^{-i}\mathcal U=0$, or if $f$ is invertible and $\lim_{n\to\infty}\operatorname{diam}\bigvee_{i=-n}^{n}f^{-i}\mathcal U=0$. They note that $f$ is expansive if and only if there is $\epsilon_0>0$ such that the cover $\mathcal O_{\epsilon_0}$ of $X$ by the open balls of radius $\epsilon_0$ is a generator for $f$; such an $\epsilon_0$ is an *expansivity constant*. If $\mathcal U$ is a generator for $f$, then $h_{\rm top}(f)=h(f,\mathcal U)$ (Theorem 10.9). Consequently (Corollary 10.10), every expansive $f$ has $h_{\rm top}(f)<\infty$, and for every expansivity constant $\epsilon_0$ and every $0<\epsilon<\epsilon_0$,

$$
h_{\rm top}(f)=\lim_{n\to\infty}\frac1n\log N_{d^f_n}(\epsilon)=\limsup_{n\to\infty}\frac1n\log N'_{d^f_n}(\epsilon).
$$

Their exercise E.10.50 asks for a proof of the following: if $f$ is a homeomorphism of a compact metric space $X$ and $\mathcal U$ is an open cover of $X$ with $\lim_{n\to\infty}\operatorname{diam}\bigvee_{i=0}^{n}f^{-i}\mathcal U=0$, then $X$ is finite. Coven and Keane call a continuous map $f:X\to X$ *positively expansive* if there is $\epsilon>0$ such that, whenever $x\ne y$, $d(f^k(x),f^k(y))>\epsilon$ for some $k\ge0$, and prove that every compact metric space that supports a continuous, one-to-one, positively expansive map is finite.

## Expansion

Derived here, not stated by the cited sources.

**One window computes the entropy.** Let $\epsilon$ be as in the definition of expansivity and fix $0<c<\epsilon$. For every $\eta>0$, the pairs $(x,y)$ with $d(x,y)\ge\eta$ form a compact set, and each such pair has an allowed time $t$ (in $\mathbb N$, or in $\mathbb Z$ in the invertible case) with $d(f^t(x),f^t(y))>c$, an open condition. Finitely many of these open tests therefore suffice: their times lie in $[0,m]$, or in $[-m,m]$, for some $m$. Take a finite open cover $\mathcal W$ whose members have diameter less than $c$. Two points in one member of the window join $\bigvee_t f^{-t}\mathcal W$, over $t\in[0,m]$ or $t\in[-m,m]$, stay within $c$ at every time of the window, so they are less than $\eta$ apart. As $\eta$ is arbitrary, $\mathcal W$ is a generator, and its window joins refine any prescribed open cover once $\eta$ is below a Lebesgue number of that cover. Sliding the window along an orbit segment of length $n$ costs only $m$ or $2m$ extra observations, so this one cover computes $h_{\rm top}(f)$. This is a topological generator, not a measurable generator modulo a measure.

**Forward time in E.10.50.** Let $f$ and $\mathcal U$ be as there, and choose $c>0$ below a Lebesgue number of $\mathcal U$. If $d(f^t(x),f^t(y))<c$ for every $t\ge0$, then $x$ and $y$ lie in a common member of $\bigvee_{i=0}^{n}f^{-i}\mathcal U$ for every $n$, so $x=y$. Thus every pair of distinct points is more than $c'$ apart at some time $t\ge0$, for any $0<c'<c$: $f$ is positively expansive, and Coven and Keane's theorem applies. Their argument, in this setting: since $f$ is injective, a pair at distance more than $c'$ still separates by more than $c'$ at some time $t\ge1$. Compactness then gives a single $k$ such that $d(f^i(x),f^i(y))\le c'$ for $i=1,\ldots,k$ implies $d(x,y)\le c'$. Applying this backwards, distances at most $c'$ at the last $k$ times of an orbit segment force distances at most $c'$ at every earlier time. Cover $X$ by $M$ sets of diameter less than $c'$ for the metric $d^f_k$, and pull this cover back to the last $k$ times of a segment. In a finite set of points, take a segment long enough for every pair to separate by more than $c'$; each pulled-back member then contains at most one of the points. So every finite subset of $X$ has at most $M$ points, and $X$ is finite. The argument uses that $f$ is one-to-one, and that every separation happens in forward time. It does not apply to a homeomorphism that is expansive only with both time directions: the shift on two-sided sequences over a finite alphabet with at least two letters is such a homeomorphism of an infinite compact metric space.

## Sources

- Y. Benoist and F. Paulin, [*Systèmes dynamiques élémentaires*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_sysdyn.pdf#page=95), §§10.1–10.3, pp. 95–99: open covers, $N_d(\epsilon)$ and $N'_d(\epsilon)$ (p. 96), $d^f_n$ (p. 97), expansive maps, generators, the remark on expansivity constants and Theorem 10.9 (p. 98), Corollary 10.10 (p. 99); [E.10.50](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_sysdyn.pdf#page=102), p. 102, with its indication on pp. 103–104.
- E. M. Coven and M. Keane, *Every compact metric space that supports a positively expansive homeomorphism is finite*, IMS Lecture Notes–Monograph Series **48** (2006), 304–305, [arXiv:math/0608257v1](https://arxiv.org/pdf/math/0608257v1): definition and Theorem on p. 304, proof on p. 305.
