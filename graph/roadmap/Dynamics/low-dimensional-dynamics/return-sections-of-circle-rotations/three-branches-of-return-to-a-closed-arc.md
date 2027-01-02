# The three branches of return to a closed arc

On the circle $\mathbb R/\mathbb Z$ let $R(x)=x+\theta$ where $0<\theta<1$ is irrational. Embed $I=[0,\beta]$ in the circle, with $0<\beta<1$ and **both endpoints included**. For a starting point $x\in I$ write $r(x)=\min\{n\ge1:R^n x\in I\}$. The two endpoint clocks determine the entire return map, including any branch consisting of a single point. Consequently the list of times attained somewhere in $I$ can differ from the list attained on sets of positive length. These are integer times between visits to one fixed arc, not the spatial gaps between consecutive members of a finite orbit in the [three-gap theorem](../../../NumberTheory/diophantine-approximation/uniform-distribution-metric/three-gap-theorem/three-gap.md).

## Depends on

- [Lebesgue measure on the real line](../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure.md): the initial law is length restricted to $I$ and divided by $\beta$.

## Proof depends on


- [Weyl's criterion](../../../NumberTheory/diophantine-approximation/uniform-distribution-metric/weyl-criterion.md) gives density of both the positive and negative orbits. For each nonzero integer $h$, the character average at $x+n\theta$ is a geometric sum divided by its length, with ratio $e^{2\pi i h\theta}\ne1$; the same holds for $-\theta$.
- [Translation invariance of length](../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/translation-invariance-of-lebesgue-measure/lebesgue-translation-invariance.md) applies on each translated piece, splitting at the circle cut when necessary.
- [Additivity of a measure on disjoint sets](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure.md) combines the lengths of the return pieces, including pieces with the same return time.
- [What a return time measures](../../ergodic-theory/return-maps-and-excursions/return-clock-and-section-law.md) identifies the integral of the first positive return time with the measure of the positive sweep.
- [A hit from a subinterval forces an endpoint hit](closed-arc-hit-at-an-endpoint.md)
- [The earliest hit from the arc is an endpoint hit](first-arc-hit-is-an-endpoint-hit.md)
- [The edge piece of an earliest-returning endpoint](earliest-endpoint-return-piece.md)
- [Strict separation of the endpoint return cuts](separation-of-endpoint-return-cuts.md)

## Expansion

1. **Express hits in fractional-part coordinates.** For each positive integer $n$ put $s_n=n\theta-\lfloor n\theta\rfloor$. For $x\in I$, a hit at time $n$ occurs exactly when $s_n\le\beta-x$ or $1-s_n\le x$, with displacement $s_n$ or $-(1-s_n)$, respectively. Positive-orbit density supplies a hit in the interior of $I$ for every starting point.

2. **Identify the cut coordinates.** For $a=r(0)$ and $b=r(\beta)$, the displacements used in the cut lemma are $u=s_a$ and $v=1-s_b$. When $a=b$ these give $u+v=1$.

3. **Compute the edge whose endpoint returns later.** The earliest-endpoint lemma gives the edge formula at an endpoint with time $\min(a,b)$, and gives both formulas when $a=b$. For the other edge, prove that the first return on $[0,\beta-u]$ is $a$ with image $x+u$, and on $[v,\beta]$ it is $b$ with image $x-v$. An earlier hit in the same direction contradicts the corresponding endpoint time. On the left edge an earlier opposite-direction hit at $n<a$ gives a hit of $0$ at $a-n$ with displacement $u+1-s_n\le\beta$; on the right edge an earlier opposite-direction hit at $n<b$ gives a hit of $\beta$ at $b-n$ with leftward displacement $v+s_n\le\beta$.

4. **Compute the middle branch.** For $\beta-u<x<v$, a rightward hit at $n$ requires $s_n<u$, so $n>a$ and $n-a$ sends $\beta$ into $I$. A leftward hit requires $1-s_n<v$, so $n>b$ and $n-b$ sends $0$ into $I$. Both bounds give $n\ge a+b$. At time $a+b$ the image is $x+u-v\in(\beta-v,u)$.

5. **Verify the interval exchange.** The right, middle, and left pieces map onto $[0,\beta-v]$, $(\beta-v,u)$, and $[u,\beta]$, respectively. Their disjoint union is $I$, and the translations preserve length. An edge of zero length is a singleton and still has its assigned return time.

6. **Compute the law and distinguish it from pointwise attainment.** Normalized length assigns branch masses $(\beta-u)/\beta$, $(\beta-v)/\beta$, and $(u+v-\beta)/\beta$ to times $a$, $b$, and $a+b$, adding masses at coincident times. For $\theta=\beta=\sqrt{2}-1$, verify $a=1$, $b=2$, $u=\beta$, and $v=1-2\theta$: time $1$ occurs at $0$, while only $2$ and $3$ have positive probability.

7. **Apply Kac’s identity and compare with the branch integral.** Density makes the positive sweep the whole circle. For invariant circle length, Kac’s identity then gives $\int_I r(x)\,dx=1$. The branch formula gives $a(\beta-u)+b(\beta-v)+(a+b)(u+v-\beta)=av+bu$ for the same integral. Thus $av+bu=1$, and the normalized mean is $1/\beta$. Substitution of $u=a\theta-\lfloor a\theta\rfloor$ and $v=\lceil b\theta\rceil-b\theta$ yields $a\lceil b\theta\rceil-b\lfloor a\theta\rfloor=1$.

## Sources

- Frédéric Paulin, [*Introduction à la théorie ergodique et aux systèmes dynamiques topologiques et différentiables*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_TheoErgSysDynM2.pdf#page=35), preliminary 2026–27 M2 course, §1.2, pp. 33–34 (positive clock and Théorème 1.2, Kac); E.7(1)–(2), p. 35, with the endpoint argument and return-map calculation on pp. 36–38.
- Université Paris-Saclay, 2024–25 M2, [*Transformations préservant la mesure*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/TD1_TheoErg2024.pdf), TD 1, exercise 3 p. 1 ([English sheet](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/TD1_TheoErg2024_en.pdf)). Both sheets ask for endpoint detection and the three-value bound.
