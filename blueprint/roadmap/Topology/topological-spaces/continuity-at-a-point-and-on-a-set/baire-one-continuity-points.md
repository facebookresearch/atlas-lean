# Points of continuity of a Baire-one map

Let $X$ be a Baire space: every countable intersection of dense open sets is dense. Let $Y$ be a metric space. A map $f:X\to Y$ is of **Baire class one** if there is a sequence of continuous maps $f_n:X\to Y$ with $f_n(x)\to f(x)$ for every $x\in X$. Then the set of points of $X$ at which $f$ is continuous is dense and $G_\delta$ in $X$.

## Finding an open set of small oscillation

Write $\omega_f(x)$ for the infimum of the diameters of $f(V)$ over open neighbourhoods $V$ of $x$, allowing infinite diameter. Continuity at $x$ is equivalent to $\omega_f(x)=0$: the small image contains $f(x)$, and conversely an image in a ball of radius $r$ has diameter at most $2r$. For each $\varepsilon>0$ the set $O_\varepsilon=\{x:\omega_f(x)<\varepsilon\}$ is open. It is precisely the union of the open sets whose images have diameter less than $\varepsilon$. The issue is why it is **dense** for this particular $f$.

Fix a nonempty open set $U$ and put $\eta=\varepsilon/4$. For each index $p$ form the closed set

$$
F_p=\bigcap_{q\ge p}\{x:d(f_p(x),f_q(x))\le\eta\}.
$$

These sets cover $X$: at each point the convergent sequence of values is Cauchy. Their interiors have dense union by the Baire property. Indeed, if a nonempty open set missed all those interiors, it would be covered by countably many relatively closed sets of empty relative interior, which is impossible in an open subspace of a Baire space. Thus for some $p$ there is a nonempty open $W\subseteq U\cap\operatorname{int} F_p$. Passing to the pointwise limit gives $d(f_p(y),f(y))\le\eta$ for **every** $y\in W$.

Shrink $W$ about one of its points until $f_p(W)$ lies in a ball of radius $\eta/2$, using continuity of this one approximant. For any two points of the smaller open set, their $f$-values are then at distance at most $\eta+\eta+\eta<\varepsilon$. Thus $U$ meets $O_\varepsilon$. Intersecting the open dense sets $O_{1/n}$ for positive integers $n$ gives exactly the continuity set. No uniform convergence on a single residual subspace is needed.

## Sources

- Frédéric Paulin, *Topologie, analyse et calcul différentiel*, ENS course, 2008–09, §5.7, [Proposition 5.47 and its proof, pp. 173–174](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_analyseI.pdf#page=173), and [Porisme 5.48, p. 174](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_analyseI.pdf#page=174). Proposition 5.47 proves ambient continuity outside a meagre set by finding a dense $G_\delta$ of continuity points. Porisme 5.48 applies it to derivatives; the variable steps above keep the difference quotients inside the interval.
