# Points of continuity of a Baire-one map

Let $X$ be a Baire space: every countable intersection of dense open sets is dense. Let $Y$ be a metric space. A map $f:X\to Y$ is of **Baire class one** if there is a sequence of continuous maps $f_n:X\to Y$ with $f_n(x)\to f(x)$ for every $x\in X$. Then the set of points at which $f$ is continuous is a dense $G_\delta$ in $X$. Its complement is meagre. The domain need not be metrizable, and the target need not be complete or separable.

Continuity here is tested from **all** of $X$. It is not enough that the restriction of $f$ to a dense $G_\delta$ be continuous. For example, the indicator of the rationals is constant on the irrationals, a dense $G_\delta$ in the real line, but is continuous at no point of the line. In particular it cannot be of Baire class one.

## Finding an open set of small oscillation

Write $\omega_f(x)$ for the infimum of the diameters of $f(V)$ over open neighbourhoods $V$ of $x$, allowing infinite diameter. Continuity at $x$ is equivalent to $\omega_f(x)=0$: the small image contains $f(x)$, and conversely an image in a ball of radius $r$ has diameter at most $2r$. For each $\varepsilon>0$ the set $O_\varepsilon=\{x:\omega_f(x)<\varepsilon\}$ is open. It is precisely the union of the open sets whose images have diameter less than $\varepsilon$. The issue is why it is **dense** for this particular $f$.

Fix a nonempty open set $U$ and put $\eta=\varepsilon/4$. For each index $p$ form the closed set

$$
F_p=\bigcap_{q\ge p}\{x:d(f_p(x),f_q(x))\le\eta\}.
$$

These sets cover $X$: at each point the convergent sequence of values is Cauchy. Their interiors have dense union by the Baire property. Indeed, if a nonempty open set missed all those interiors, it would be covered by countably many relatively closed sets of empty relative interior, which is impossible in an open subspace of a Baire space. Thus for some $p$ there is a nonempty open $W\subseteq U\cap\operatorname{int} F_p$. Passing to the pointwise limit gives $d(f_p(y),f(y))\le\eta$ for **every** $y\in W$.

Shrink $W$ about one of its points until $f_p(W)$ lies in a ball of radius $\eta/2$, using continuity of this one approximant. For any two points of the smaller open set, their $f$-values are then at distance at most $\eta+\eta+\eta<\varepsilon$. Thus $U$ meets $O_\varepsilon$. Intersecting the open dense sets $O_{1/n}$ for positive integers $n$ gives exactly the continuity set. No uniform convergence on a single residual subspace is needed.

## A derivative as a pointwise limit

Let $I$ be an open real interval, $F$ a real Banach space, and $g:I\to F$ differentiable at every point. Its [derivative](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md) $g':I\to F$ is continuous at every point of a dense $G_\delta$ in $I$, for the norm topology of $F$. This does not assert that $g$ is continuously differentiable on an open dense set.

For positive integers $n$, take $h_n(x)=1/n$ if $I$ has no finite right endpoint. If its right endpoint is $b<\infty$, take $h_n(x)=\min\{1/n,(b-x)/2\}$. In both cases the step is positive, is continuous in $x$, tends to zero, and keeps $x+h_n(x)$ in $I$. Thus the difference quotients

$$
q_n(x)=\frac{g(x+h_n(x))-g(x)}{h_n(x)}
$$

are continuous on the **whole** interval and converge pointwise to $g'$. In the general result the Baire property of $X$ is a hypothesis. Here it follows from the [Baire category theorem](../baire-category-theorem.md): $\mathbb R$ is a complete metric space, and its open subspace $I$ is Baire. We can therefore apply the result to the pointwise limit of the $q_n$ on $I$. A fixed step $1/n$ without the endpoint adjustment would not define a map on all of a bounded interval.

## Depends on

- [Continuous maps](../../topological-spaces/continuous-map.md)
- [Metric balls](../../metric-spaces/metric-open-ball.md)

## Proof depends on

- [Density tested on nonempty open sets](../../topological-spaces/topological-bases-and-countability-axioms/dense-iff-meets-nonempty-basis-elements.md)
- [Closed sets](../../topological-spaces/open-and-closed-sets/closed-set.md)
- [Interiors](../../topological-spaces/open-and-closed-sets/interior-of-subset.md)

## Sources

- Frédéric Paulin, *Topologie, analyse et calcul différentiel*, ENS course, 2008–09, §5.7, [Proposition 5.47 and its proof, pp. 173–174](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_analyseI.pdf#page=173), and [Porisme 5.48, p. 174](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_analyseI.pdf#page=174). Proposition 5.47 proves ambient continuity outside a meagre set by finding a dense $G_\delta$ of continuity points. Porisme 5.48 applies it to derivatives; the variable steps above keep the difference quotients inside the interval.
- Luis Bernal-González and Antonio Bonilla, [*Prescribed sets of continuity: Baire–Kuratowski theorem, derivatives, and lineability*](https://doi.org/10.1016/j.jmaa.2022.126373), *Journal of Mathematical Analysis and Applications* **515** (2022), article 126373, §1, first paragraph. For a map from a topological space to a metrizable space, the whole set of continuity points is a $G_\delta$; this part does not require a Baire domain.
