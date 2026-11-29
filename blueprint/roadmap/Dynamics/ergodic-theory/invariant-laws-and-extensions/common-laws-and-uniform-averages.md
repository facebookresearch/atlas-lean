# Common laws and uniform orbit averages

Let $T:X\to X$ be continuous on a nonempty compact metric space. A Borel probability $\mu$ is invariant when $T_*\mu=\mu$. Give probabilities the weak topology tested by continuous functions, not the total variation norm. For $n\ge1$, write $A_n f(x)=n^{-1}\sum_{j=0}^{n-1}f(T^j x)$. The distinction between a limit along one orbit and a limit uniform in its starting point matters: a failure of uniformity can be witnessed by a different orbit segment at each length.

For a rotation the equicontinuity criterion has a concrete interpretation. Let $G$ be a compact Hausdorff group, $g\in G$, and $H=\overline{\langle g\rangle}$. Left translation by $g$ is transitive exactly when $H=G$: a proper $H$ leaves the nontrivial coset space $H\backslash G$ fixed, whereas dense powers give a dense orbit through every point. Here transitivity means that some integer iterate of one nonempty open set meets the other. If $H=G$, invariance under $g$ implies invariance under every left translation: for $f\in C(G,\mathbb R)$, $h\mapsto f(h\,\cdot)$ is continuous in the uniform norm, and the integral agrees on the dense powers. Thus Haar is the unique invariant regular probability. If $H$ is proper, Haar on $H$ gives a different law on $G$. This argument uses density, not sequential density. On $\mathbb R^d/\mathbb Z^d$ the dense-powers condition is $k\cdot g\notin\mathbb Z$ for every $0\ne k\in\mathbb Z^d$: a resonant character is constant along the orbit, while in the absence of resonance the geometric sums for all nonconstant characters have mean zero.

## Expansion

- Two commuting continuous self-maps $S,T$ have a common invariant probability: start with a $T$-invariant law, average its first $n$ pushforwards under $S$, and pass to a weak cluster point. Every summand remains $T$-invariant; applying $S_*$ loses only the two end terms in the difference of the averages.
- $T$ has a unique invariant probability $\mu$ if and only if, for each $f\in C(X,\mathbb R)$, $A_nf$ converges uniformly to a constant; the constant is $\int f\,d\mu$. Indeed the empirical laws of segments of lengths $n_k\to\infty$, even with varying starts $x_k$, have only invariant weak limits: the change on testing against $f\circ T$ instead of $f$ is at most $2\|f\|_\infty/n_k$. Conversely, integrate the averages under each invariant law.
- In the uniquely ergodic case, every nonempty closed forward-invariant subset contains $\operatorname{supp}\mu$ (apply existence on that subset). Thus every forward orbit is dense exactly when the support is all of $X$. On the one-point compactification of $\mathbb R$, translation by one fixes infinity and has only $\delta_\infty$ as invariant probability: the translates of $[0,1)$ are disjoint and cover the line.
- A topologically transitive homeomorphism of a nonempty compact Hausdorff space whose forward iterates form an equicontinuous family has a unique invariant **regular Borel** probability. For each real continuous $f$, the averages are bounded and equicontinuous, so Arzelà–Ascoli makes them relatively compact in the supremum norm. The endpoint estimate makes every subsequential limit invariant. A continuous invariant function must be constant: otherwise disjoint open level sets violate transitivity. Integrating against an invariant regular probability fixes the constant for every subsequence and every such law.
- For a homeomorphism $T$ and real $u\in C(X)$, the integrals of $u$ vanish for **all** invariant probabilities exactly when $u$ is a supremum-norm limit of functions $v\circ T-v$ with $v\in C(X,\mathbb R)$. The varying-start argument gives $\|A_nu\|_\infty\to0$, and $u-A_nu$ is a continuous coboundary by telescoping. No single continuous transfer for $u$ is asserted.

## Depends on

- [Averages of a bounded observable](../birkhoff-ergodic-theorem/norm-birkhoff-average-le-of-bounded.md)
- [Haar measure](../../../MeasureTheory/haar-measure/is-haar-measure.md)

## Proof depends on

- [Existence of an invariant law for one map](../krylov-bogolyubov.md)
- [Weak compactness from tightness on a Polish space](../../../Probability/convergence-of-measures/prokhorov-theorem-on-a-polish-space.md)
- [Invariance of the integral of an orbit average](../birkhoff-ergodic-theorem/integral-birkhoff-average-of-measure-pre.md)
- [Uniqueness of regular Haar measure up to scale](../../../MeasureTheory/haar-measure/existence-and-uniqueness-of-haar-measure/is-mul-left-invariant-eq-smul-of-regular.md)
- [Uniform density of a separating character algebra](../../../Topology/function-spaces/stone-weierstrass-star-subalgebra.md)

## Sources

- F. Paulin, [*Introduction à la théorie ergodique et aux systèmes dynamiques topologiques et différentiables*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_TheoErgSysDynM2.pdf), M2, 2026–27, Prop. 0.6 and E.2, pp. 25–28; Props. 4.3–4.4, pp. 103–105. Prop. 4.3 states the common pointwise limit; letting the initial point vary in its compactness argument gives the uniform version. E.69(1–2), pp. 199–200 and 205–206, gives the equicontinuous metric case and the compact-group case. For the compact Hausdorff formulation use [Arzelà–Ascoli for real-valued tests](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/ContinuousMap/Bounded/ArzelaAscoli.lean#L113-L116) and [existence of a regular invariant law](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Dynamics/Ergodic/EmpiricalMeasure.lean#L106-L112).
- Y. Benoist and F. Paulin, [*Systèmes dynamiques élémentaires*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_sysdyn.pdf), E.4.25(1–4), pp. 35–37 (continuous transfers); Props. 5.1–5.2, pp. 38–40, and E.5.26(1–2), p. 44 (support and compactification).
- F. Paulin, [*Introduction aux systèmes dynamiques topologiques et différentiables*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_SysDynM2.pdf), M2, 2022–23, Prop. 1.8, p. 17, E.2, pp. 18 and 29, and Prop. 3.2, p. 52. The commuting pair also occurs in Paris-Saclay M2, [TD 1](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/TD1_TheoErg2024_en.pdf), 2024–25, ex. 1, p. 1.
