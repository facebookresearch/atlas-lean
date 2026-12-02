# Induced length metric and length spaces

- [Length of a concatenated path](e-variation-on-trans-le.md)
- [Induced length distance](induced-length-edist.md)
- [Length space](is-length-space.md)
- [The length distance dominates the distance](edist-le-induced-length-edist.md)
- [The length distance is at most the length of any path](induced-length-edist-le-e-variation-on.md)
- [Length distance from a point to itself](induced-length-edist-self.md)
- [Symmetry of the induced length distance](induced-length-edist-comm.md)
- [Length distance between points not joined by a path](induced-length-edist-eq-top-of-is-empty.md)
- [Criterion for a length space](is-length-space-iff-le.md)
- [Triangle inequality for the induced length distance](induced-length-edist-triangle.md)

## Taking the length distance twice

Let $d$ be a metric on $X$, and suppose every pair of points can be joined by a continuous path of finite $d$-length. The [induced length distance](induced-length-edist.md) $D$ is then a finite metric. Does using $D$ in place of $d$ change the paths over which the next infimum is taken? It can change which paths are continuous, but **the rectifiable paths and their lengths stay the same**. In particular the length distance induced by $D$ is $D$ itself.

To see why, fix a $d$-continuous rectifiable path $c:[0,1]\to X$. Write $V(s,t)$ for its $d$-length on $[s,t]$ and $A(t)=V(0,t)$. Lengths add at a cut: inserting the cut can only increase a partition sum, and partitions of the two pieces can be joined. Thus $V(s,t)=A(t)-A(s)$ for $s\le t$.

The function $A$ is continuous, even if $c$ pauses. For $t>0$, take a partition of $[0,t]$ whose sum is within $\varepsilon$ of $A(t)$. Move its last endpoint to $s < t$, keeping $s$ beyond the penultimate point. As $s\uparrow t$ the last chord converges to the original chord by continuity of $c$. Hence $\liminf_{s\uparrow t}A(s)\ge A(t)-\varepsilon$; monotonicity gives the other bound. Applying this argument to the reversed path gives right continuity of $A$, since $A(t)=A(1)-V(t,1)$.

The subpath from $c(s)$ to $c(t)$ is itself a competitor for $D$. Consequently, for $s\le t$,

$$d(c(s),c(t))\le D(c(s),c(t))\le V(s,t).$$

The upper bound tends to zero on shrinking subintervals at each time, so the *same parametrised path* is $D$-continuous. Sum the inequalities over any partition. The right side adds to $A(1)$, while the supremum of the left sums is $A(1)$. Thus the $D$-length is exactly $A(1)$. Conversely, $d\le D$ makes every $D$-continuous rectifiable path $d$-continuous and rectifiable. The two infima therefore use precisely the same finite-length competitors at the same costs. This argument also covers the extended distance if rectifiable connectivity is dropped: for a pair with no finite-length competitor both infima are $\infty$.

Sources: Frédéric Paulin, *Topologie, analyse et calcul différentiel*, [§1.3(vii), p. 21](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_analyseI.pdf#page=21); Anton Petrunin and Sergio Zamora Barrera, *What is differential geometry?: curves and surfaces*, [§2G, Exercise 2.20, p. 24](https://arxiv.org/pdf/2012.11814v7#page=24) and [its semisolution, p. 187](https://arxiv.org/pdf/2012.11814v7#page=187); Stephanie Alexander, Vitali Kapovitch and Anton Petrunin, *Alexandrov geometry: foundations*, [§2C, p. 24, before Definition 2.7](https://arxiv.org/pdf/1903.08539v6#page=24).

## The strict-radius modulus on a length space

On the two-point space $\{0,1\}$ with its usual distance, the identity map changes by at most $0$ over distances **strictly less** than $1$, but by $1$ over distances at most $1$. Nor can a step of size $1$ be split into two steps each smaller than $1$. Both obstructions disappear when the source metric is a length metric, the first for continuous maps and the second without any regularity assumption.

Let $f:X\to Y$ be a map of metric spaces. For each finite real $h\ge 0$, set

$$\omega_f(h)=\sup\{d_Y(f(x),f(y)):x,y\in X,\ d_X(x,y) < h\}.$$

Take the supremum in $[0,\infty]$: unbounded increments give $\infty$, and the empty supremum is $0$. In particular $\omega_f(0)=0$.

Suppose $X$ is a [length space](is-length-space.md). If $a,b>0$ and $d_X(x,y) < a+b$, there is a path from $x$ to $y$ of length $L < a+b$, because the [induced length distance](induced-length-edist.md) is an infimum equal to $d_X(x,y)$. For every point $w$ on the path the subdivision at its parameter gives $d_X(x,w)+d_X(w,y)\le L$. Thus the two open balls $B(x,a)$ and $B(y,b)$ cover the path. Its image is connected and meets both balls, so some point $z$ of the path belongs to both. No shortest path is needed.

For **subadditivity**, apply the triangle inequality at $f(z)$. The two image increments are bounded by $\omega_f(a)$ and $\omega_f(b)$, respectively. Taking the supremum over $x,y$ gives

$$\omega_f(a+b)\le \omega_f(a)+\omega_f(b).$$

If either radius is zero this is equality. On the two-point space above, by contrast, $\omega_f(2)=1>0=2\omega_f(1)$.

For **pairs at the boundary**, suppose $f$ is continuous and $h>0$. If $d_X(x,y)=h$, use the same two balls with radii $h$ and $1/n$ for each $n\ge1$. They give $z_n$ with $d_X(x,z_n) < h$ and $z_n\to y$. Hence $d_Y(f(x),f(z_n))\to d_Y(f(x),f(y))$. Each term is bounded by $\omega_f(h)$, so the boundary increment is too. Pairs strictly inside the radius already satisfy this bound; the reverse supremum inequality is inclusion. Consequently

$$\omega_f(h)=\sup\{d_Y(f(x),f(y)):x,y\in X,\ d_X(x,y)\le h\}.$$

At $h=0$ the closed condition admits only diagonal pairs, whose increments are zero, so equality there needs no continuity.

Source: Frédéric Paulin, *Topologie, analyse et calcul différentiel* (ENS, 2008–09), [§1.3, example (vii), p. 21](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_analyseI.pdf#page=21) for length distance, and [§5.3, remarks (2)–(3), pp. 151–152](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_analyseI.pdf#page=151) for the two modulus formulas.
