# The three branches of return to a closed arc

On the circle $\mathbb R/\mathbb Z$ let $R(x)=x+\theta$ where $0<\theta<1$ is irrational. Embed $I=[0,\beta]$ in the circle, with $0<\beta<1$ and **both endpoints included**. For a starting point $x\in I$ write $r(x)=\min\{n\ge1:R^n x\in I\}$. The two endpoint clocks determine the entire return map, including any branch consisting of a single point. Consequently the list of times attained somewhere in $I$ can differ from the list attained on sets of positive length. These are integer times between visits to one fixed arc, not the spatial gaps between consecutive members of a finite orbit in the [three-gap theorem](../../../NumberTheory/diophantine-approximation/uniform-distribution-metric/three-gap-theorem/three-gap.md).

## Depends on

- [Lebesgue measure on the real line](../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure.md): the initial law is length restricted to $I$ and divided by $\beta$.

## Proof depends on

- [Weyl's criterion](../../../NumberTheory/diophantine-approximation/uniform-distribution-metric/weyl-s-equidistribution-criterion/weyl-criterion.md) gives density of both the positive and negative orbits. For each nonzero integer $h$, the character average at $x+n\theta$ is a geometric sum divided by its length, with ratio $e^{2\pi i h\theta}\ne1$; the same holds for $-\theta$.
- [Translation invariance of length](../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/translation-invariance-of-lebesgue-measure/lebesgue-translation-invariance.md) applies on each translated piece, splitting at the circle cut when necessary.
- [Additivity of a measure on disjoint sets](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure.md) combines the lengths of the return pieces, including pieces with the same return time.
- [What a return time measures](../../ergodic-theory/return-maps-and-excursions/return-clock-and-section-law.md) identifies the integral of the first positive return time with the measure of the positive sweep.

## Expansion

1. **Detect a hit at an endpoint.** Write $s_n=\{n\theta\}$ for fractional part. A point $x\in I$ returns at positive time $n$ (not necessarily for the first time) precisely if $s_n\le\beta-x$ or $1-s_n\le x$. These give displacements $s_n$ to the right and $-(1-s_n)$ to the left. Thus if some $x\in[c,d]\subseteq I$ hits $I$ at time $n$, then $c$ or $d$ hits it at that time. Density ensures a positive hit for every starting point.
2. **Locate the cuts.** Let $a=r(0)$, $b=r(\beta)$, $u=s_a$ and $v=1-s_b$. Then $0<u,v\le\beta$ and $u+v>\beta$. If $a<b$ and $u+v\le\beta$, time $b-a$ sends $\beta$ to $\beta-v-u\in I$ too soon. If $b<a$, time $a-b$ would send $0$ to $u+v\in I$ too soon. If $a=b$ then $u+v=1$.
3. **First returns at the edges.** On $[0,\beta-u]$ the first time is $a$, with return $x+u$. An earlier rightward hit contradicts the definition of $a$; an earlier leftward hit at $n<a$ would give $1-s_n\le x\le\beta-u$, so $0$ hits at $a-n$ with displacement $u+1-s_n\le\beta$. On $[v,\beta]$ the first time is $b$, with return $x-v$: an earlier rightward hit would likewise give a return of $\beta$ at $b-n$, while an earlier leftward hit is excluded by $b$.
4. **First return in the middle.** For $\beta-u<x<v$, a rightward hit at $n$ has $s_n<u$. Hence $n>a$ and $n-a$ sends $\beta$ into $I$, so $n\ge a+b$. A leftward hit has $1-s_n<v$, giving $n>b$ and a hit of $0$ at $n-b$. Time $a+b$ works in either case: $x+u-v$ lies in $(\beta-v,u)$. Thus the middle time is exactly $a+b$.
5. **Exchange of intervals.** The images of the right, middle and left pieces are respectively $[0,\beta-v]$, $(\beta-v,u)$ and $[u,\beta]$. They partition $I$, so the return map is a length-preserving bijection. An edge with zero length is still an actual singleton with its own assigned return time.
6. **The law need not see all three values.** Under normalised length the masses contributed at $a,b,a+b$ are, in that order, $(\beta-u)/\beta$, $(\beta-v)/\beta$, and $(u+v-\beta)/\beta$; add coincident contributions. For $\theta=\beta=\sqrt2-1$, one has $a=1$, $b=2$, $u=\beta$, $v=1-2\theta$. The point $0$ has time $1$, but only $2$ and $3$ have positive probability.
7. **Integrate the return clock.** Every positive orbit meets the interior of $I$, so the positive sweep is the whole circle. For invariant circle length, Kac’s identity gives $\int_I r(x)\,dx=1$. On the three pieces the same integral is $a(\beta-u)+b(\beta-v)+(a+b)(u+v-\beta)=av+bu$. Thus $av+bu=1$, and the mean under normalised length on $I$ is $1/\beta$. Substituting $u=a\theta-\lfloor a\theta\rfloor$ and $v=\lceil b\theta\rceil-b\theta$ gives $a\lceil b\theta\rceil-b\lfloor a\theta\rfloor=1$.

## Sources

- Frédéric Paulin, [*Introduction à la théorie ergodique et aux systèmes dynamiques topologiques et différentiables*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_TheoErgSysDynM2.pdf#page=35), preliminary 2026–27 M2 course, §1.2, pp. 33–34 (positive clock and Théorème 1.2, Kac); E.7(1)–(2), p. 35, with the endpoint argument and return-map calculation on pp. 36–38.
- Université Paris-Saclay, 2024–25 M2, [*Transformations préservant la mesure*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/TD1_TheoErg2024.pdf), TD 1, exercise 3 p. 1 ([English sheet](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/TD1_TheoErg2024_en.pdf)). Both sheets ask for endpoint detection and the three-value bound.
