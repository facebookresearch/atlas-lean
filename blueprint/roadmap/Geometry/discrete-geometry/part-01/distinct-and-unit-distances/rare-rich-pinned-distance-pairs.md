# The uniform rarity question for large pinned distance fibers

For a finite set $P\subset\mathbb R^2$ and distinct $x,y\in P$, let $k_P(x,y)=\#\{z\in P\setminus\{x\}:d(z,x)=d(y,x)\}$, the number of points of $P$ other than $x$ at the distance of $y$ from $x$, $y$ included. For $n\ge2$ and $s\gt0$, let

$$F_n(s)=\sup_{P\subset\mathbb R^2,\ |P|=n}\frac{\#\{(x,y)\in P^2:x\ne y,\ k_P(x,y)\ge n^s\}}{n(n-1)}.$$

The *uniform rarity question for large pinned distance fibers* asks whether $F_n(s)\to0$ as $n\to\infty$ for every fixed $s\gt0$.

## Depends on

- [Distinct distances from a pin](distinct-distances-from.md)
- Pinned distance fibers counted away from the pin, and the finite-set normalized supremum.

## Remarks

**Erdős Problem 604.** The question is posed here in the terms of OpenAI's preprint below, not in Erdős's. Erdős Problem 604 asks: "Given $n$ distinct points $A\subset\mathbb{R}^2$ must there be a point $x\in A$ such that $\#\{ d(x,y) : y \in A\} \gg n^{1-o(1)}$? Or even $\gg n/\sqrt{\log n}$?", and calls it "The pinned distance problem, a stronger form of [89]". It records: "The best known bound is $\gg n^{c-o(1)}$, due to Katz and Tardos [KaTa04], where $c=\frac{48-14e}{55-16e}=0.864137\cdots$." The preprint's Corollary 1.2, quoted below, derives from a positive answer for every $s\gt0$ a pin with at least $n^{1-\varepsilon}$ distinct nonzero distances in every sufficiently large $n$-point planar set.

**Known results.**

- Pach and Tardos: "It is proved that, for any $\varepsilon\gt0$ and $n\gt n_0(\varepsilon)$, every set of $n$ points in the plane has at most $n^{\frac{11e-3}{5e-1}+\varepsilon}$ triples that induce isosceles triangles. (Here $e$ denotes the base of the natural logarithm, so the exponent is roughly $2.136$.) This easily implies the best currently known lower bound, $n^{\frac{4e}{5e-1}-\varepsilon}$, for the smallest number of distinct distances determined by $n$ points in the plane, due to Solymosi–Cs. Tóth and Tardos." (Abstract.)
- Katz and Tardos: "This note combines the techniques of two earlier papers [T] and [K] for an improved lower bound on the long standing (see e.g. [E],[M],[SzT], and [CSzT]) Erdős problem on distinct distances in the plane: Given $n$ distinct points in the plane what is the minimum number of distinct distances they determine." (Abstract.) Erdős Problem 604 credits them with its best known bound, quoted above.
- Guth and Katz: "In this paper, we prove that a set of $N$ points in $\mathbf{R}^2$ has at least $c\,\frac{N}{\log N}$ distinct distances, thus obtaining the sharp exponent in a problem of Erdős." (Abstract.) Their count is of the distinct distances between all pairs of points, not of those from one point.

**Unrefereed claims.** OpenAI's preprint "The weak pinned planar distance theorem" (23 September 2026) defines $k_P$ and $F_n(s)$ as above, with $D_x(P)=\{\lVert y-x\rVert_2:y\in P\setminus\{x\}\}$ for a point $x\in P$ (Section 1). Its abstract reads: "We prove the weak pinned Erdős distinct-distance conjecture. For every fixed $\varepsilon\gt0$, all but $o(n)$ points of any $n$-point planar set determine at least $n^{1-\varepsilon}$ distinct nonzero distances." Its Theorem 1.1 reads: "For every fixed $s\gt0$, one has $F_n(s)\longrightarrow0$ as $n\longrightarrow\infty$." Its Corollary 1.2 reads: "For every fixed $\varepsilon\gt0$, $\sup_{P\subset\mathbb{R}^2,\,|P|=n}\frac{|\{x\in P:|D_x(P)|\lt n^{1-\varepsilon}\}|}{n}\longrightarrow0$. In particular, every sufficiently large $n$-point planar set has a pin determining at least $n^{1-\varepsilon}$ distinct nonzero distances." The source is an unrefereed preprint.

## Sources

- T. F. Bloom, *Erdős Problems*, Problem 604, <https://www.erdosproblems.com/604>, as read on 28 November 2026: the problem, its name "The pinned distance problem" and its record of Katz and Tardos's bound.
- J. Pach and G. Tardos, "Isosceles triangles determined by a planar point set", *Graphs and Combinatorics* 18(4) (2002), 769–779, Abstract, <https://doi.org/10.1007/s003730200063>.
- N. H. Katz and G. Tardos, "A new entropy inequality for the Erdős distance problem", in J. Pach (ed.), *Towards a Theory of Geometric Graphs*, Contemporary Mathematics 342, American Mathematical Society (2004), 119–126, Abstract, <https://doi.org/10.1090/conm/342/06136>.
- L. Guth and N. H. Katz, "On the Erdős distinct distances problem in the plane", *Annals of Mathematics* 181(1) (2015), 155–190, Abstract, <https://doi.org/10.4007/annals.2015.181.1.2>.
- OpenAI, "The weak pinned planar distance theorem", preprint, September 23, 2026, Abstract and Section 1 (the definitions, Theorem 1.1 and Corollary 1.2), <https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-weak-pinned-planar-distance-theorem-September-23-2026/paper.pdf>.
