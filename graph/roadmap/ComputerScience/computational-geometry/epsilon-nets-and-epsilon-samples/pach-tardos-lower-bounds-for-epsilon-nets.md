# Pach–Tardos tight lower bounds for geometric ε-nets

Dual range spaces of planar axis-parallel rectangles, and point sets in four-space with respect to halfspaces, can require ε-nets of size (1/ε)log(1/ε), while planar point sets with respect to axis-parallel rectangles can require (1/ε)loglog(1/ε); these are distinct theorems.

**Theorem (Pach and Tardos, 2013).** For a finite nonempty set $X$, a family $\mathcal{R}$ of subsets of the ambient space and $0 < \varepsilon < 1$, a set $N \subseteq X$ is an *$\varepsilon$-net of $X$ with respect to $\mathcal{R}$* if $N \cap R \ne \emptyset$ for every $R \in \mathcal{R}$ with $|R \cap X| \ge \varepsilon|X|$. For a family $\mathcal{F}$ of $n \ge 1$ sets in $\mathbb{R}^2$, the *dual range space* has ground set $\mathcal{F}$ and ranges $\mathcal{F}_x = \{F \in \mathcal{F} : x \in F\}$, $x \in \mathbb{R}^2$; an $\varepsilon$-net of it is a subfamily $\mathcal{N} \subseteq \mathcal{F}$ containing a set through every point that lies in at least $\varepsilon n$ members of $\mathcal{F}$. Logarithms are binary. There is an absolute constant $C > 0$ such that for every $0 < \varepsilon < 1$ and every integer $n > n_0(\varepsilon)$ the following hold.

(i) *Dual rectangles* (Theorem 1). There is a family of $n$ axis-parallel rectangles in $\mathbb{R}^2$ whose dual range space has VC-dimension $2$ and in which every $\varepsilon$-net has at least $C \varepsilon^{-1} \log(1/\varepsilon)$ members.

(ii) *Anchored boxes in* $\mathbb{R}^4$ (Theorem 2). There are a set $X$ of $n$ points in $\mathbb{R}^4$ and a family $\mathcal{B}$ of closed axis-parallel boxes each having a vertex at the origin, inducing a range space of VC-dimension $2$ on $X$, such that every $\varepsilon$-net of $X$ with respect to $\mathcal{B}$ has at least $C \varepsilon^{-1}\log(1/\varepsilon)$ points.

(iii) *Halfspaces in* $\mathbb{R}^4$ (Theorem 3). There is a set $X$ of $n$ points in $\mathbb{R}^4$ and a family of closed halfspaces inducing a range space of VC-dimension $2$ on $X$ in which every $\varepsilon$-net has at least $C \varepsilon^{-1}\log(1/\varepsilon)$ points; in particular every $\varepsilon$-net of $X$ with respect to all closed halfspaces of $\mathbb{R}^4$ has at least that many points.

(iv) *Primal rectangles* (Theorem 4). There is a set $X$ of $n$ points in $\mathbb{R}^2$ such that every $\varepsilon$-net of $X$ with respect to axis-parallel rectangles has at least $C \varepsilon^{-1} \log\log(1/\varepsilon)$ points (vacuous when $\log\log(1/\varepsilon) \le 0$); the witnessing family of rectangles induces a range space of VC-dimension at most $3$. On a finite set, open and closed rectangles cut out the same subsets, so the convention does not matter.

The dual bound (i) is stronger than the primal bound (iv) by a $\log(1/\varepsilon)$ versus $\log\log(1/\varepsilon)$ factor; (ii) is derived from (i) and (iii) from (ii), while (iv) has an independent random construction.

## Expansion

Theorem 1. For integers $c \ge 2$, $d \ge 1$, $0 \le k \le d$, strings $u \in [c]^k$, $v \in [c]^{d-k}$ with $c$-ary values $\bar u, \bar v$, let $R^k_{u,v} = (\bar u, \bar u + c^{-k}) \times (\bar v, \bar v + c^{k-d})$ and let $\mathcal{R}(c, d)$ consist of those with last digits $u_k = v_{d-k}$, so $|\mathcal{R}(c,d)| = (d+1)c^{d-1}$. Lemma 2.1: a subfamily containing no $r$-element range of the dual space has at most $(r-1)\frac{c-1}{c-2}c^{d-1}$ members; Lemma 2.2: any two intersecting members are comparable in a projection order, so the primal and dual VC-dimensions are $2$. With $r = \lceil \log(1/\varepsilon)/6 \rceil$, $c = 4$, $d = 3r - 4$ one has $\varepsilon|\mathcal{R}| < r$, so the complement of a net contains no $r$-element range and the net has at least $|\mathcal{R}|/2 \ge \varepsilon^{-1}\log(1/\varepsilon)/12$ members. Arbitrary $n$ is reached by replacing each rectangle with a chain of $t$ slightly perturbed nested copies.

Theorem 2: with the rectangles closed and in the open first quadrant, map $R = [x_1, x_2] \times [y_1, y_2]$ to $p(R) = (x_1, 1/x_2, y_1, 1/y_2) \in \mathbb{R}^4$; a point $q = (a, b)$ lies in $R$ iff $p(R) \in [0, a] \times [0, 1/a] \times [0, b] \times [0, 1/b]$. Theorem 3 (Lemma 2.3): rescale each coordinate so that consecutive distinct coordinate values of the points differ by a factor greater than $4$; then each box $[0, b_1] \times \dots \times [0, b_4]$ with the $b_i$ coordinate values cuts out of the point set exactly the points of the closed halfspace $\sum_i x_i / b_i \le 4$. Theorem 4 uses a random point set in the unit square and the Chen–Pach–Szegedy–Tardos property of random sets with respect to rectangles (Lemma 3.1).

Key unstated prerequisites needed before this node is ready for formalization:

- The product rectangle family and the counting bound for sets avoiding all $r$-element dual ranges
- The reciprocal lifting of planar rectangles to anchored boxes in four dimensions and the coordinate rescaling that turns anchored boxes into halfspaces
- Random point sets with respect to axis-parallel rectangles

## Depends on

- [ε-net and ε-sample of a range space](epsilon-net.md)
- [VC dimension of axis-parallel rectangles](vc-dimension-of-axis-parallel-rectangles.md)

## Proof depends on

- [ε-net and ε-sample of a range space](epsilon-net.md)
- [VC dimension of axis-parallel rectangles](vc-dimension-of-axis-parallel-rectangles.md)

## Sources

- J. Pach and G. Tardos, "Tight lower bounds for the size of epsilon-nets", *Journal of the American Mathematical Society* 26(3) (2013), 645–658, [https://doi.org/10.1090/s0894-0347-2012-00759-0](https://doi.org/10.1090/s0894-0347-2012-00759-0) (Theorems 1–4 and Lemmas 2.1–2.3; the introduction restates the Komlós–Pach–Woeginger bounds and attributes Theorem A to Matoušek–Seidel–Welzl and Matoušek).
