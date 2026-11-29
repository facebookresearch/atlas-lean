# Common laws and uniform orbit averages

Let $T:X\to X$ be continuous on a nonempty compact metric space. A Borel probability $\mu$ is invariant when $T_*\mu=\mu$. Give probabilities the weak topology tested by continuous functions, not the total variation norm. For $n\ge1$, write $A_n f(x)=n^{-1}\sum_{j=0}^{n-1}f(T^j x)$. The distinction between a limit along one orbit and a limit uniform in its starting point matters: a failure of uniformity can be witnessed by a different orbit segment at each length.

## Expansion

- Two commuting continuous self-maps $S,T$ have a common invariant probability: start with a $T$-invariant law, average its first $n$ pushforwards under $S$, and pass to a weak cluster point. Every summand remains $T$-invariant; applying $S_*$ loses only the two end terms in the difference of the averages.
- $T$ has a unique invariant probability $\mu$ if and only if, for each $f\in C(X,\mathbb R)$, $A_nf$ converges uniformly to a constant; the constant is $\int f\,d\mu$. Indeed the empirical laws of segments of lengths $n_k\to\infty$, even with varying starts $x_k$, have only invariant weak limits: the change on testing against $f\circ T$ instead of $f$ is at most $2\|f\|_\infty/n_k$. Conversely, integrate the averages under each invariant law.
- In the uniquely ergodic case, every nonempty closed forward-invariant subset contains $\operatorname{supp}\mu$ (apply existence on that subset). Thus every forward orbit is dense exactly when the support is all of $X$. On the one-point compactification of $\mathbb R$, translation by one fixes infinity and has only $\delta_\infty$ as invariant probability: the translates of $[0,1)$ are disjoint and cover the line.
- For translation by $a$ on $\mathbb R^d/\mathbb Z^d$, Haar is the unique invariant probability precisely if $k\cdot a\notin\mathbb Z$ for all nonzero integer frequencies $k$. Each nonconstant character then has a geometric-progression average tending to zero uniformly in the start; in the resonant case, Haar on the closure of the cyclic subgroup is another invariant law.
- For a homeomorphism $T$ and real $u\in C(X)$, the integrals of $u$ vanish for **all** invariant probabilities exactly when $u$ is a supremum-norm limit of functions $v\circ T-v$ with $v\in C(X,\mathbb R)$. The varying-start argument gives $\|A_nu\|_\infty\to0$, and $u-A_nu$ is a continuous coboundary by telescoping. No single continuous transfer for $u$ is asserted.

## Depends on

- [Averages of a bounded observable](../birkhoff-ergodic-theorem/norm-birkhoff-average-le-of-bounded.md)
- [Haar measure](../../../MeasureTheory/haar-measure/is-haar-measure.md)

## Proof depends on

- [Existence of an invariant law for one map](../krylov-bogolyubov.md)
- [Weak compactness from tightness on a Polish space](../../../Probability/convergence-of-measures/prokhorov-theorem-on-a-polish-space.md)
- [Invariance of the integral of an orbit average](../birkhoff-ergodic-theorem/integral-birkhoff-average-of-measure-pre.md)
- [Uniform density of a separating character algebra](../../../Topology/function-spaces/stone-weierstrass-star-subalgebra.md)

## Sources

- F. Paulin, [*Introduction à la théorie ergodique et aux systèmes dynamiques topologiques et différentiables*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_TheoErgSysDynM2.pdf), M2, 2026–27, Prop. 0.6 and E.2, pp. 25–28; Props. 4.3–4.4, pp. 103–105. Prop. 4.3 states the common pointwise limit; letting the initial point vary in its compactness argument gives the uniform version.
- Y. Benoist and F. Paulin, [*Systèmes dynamiques élémentaires*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_sysdyn.pdf), E.4.25(1–4), pp. 35–37 (continuous transfers); Props. 5.1–5.2, pp. 38–40, and E.5.26(1–2), p. 44 (support and compactification).
- F. Paulin, [*Introduction aux systèmes dynamiques topologiques et différentiables*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_SysDynM2.pdf), M2, 2022–23, Prop. 1.8, p. 17, E.2, pp. 18 and 29, and Prop. 3.2, p. 52. The commuting pair also occurs in Paris-Saclay M2, [TD 1](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/TD1_TheoErg2024_en.pdf), 2024–25, ex. 1, p. 1.
