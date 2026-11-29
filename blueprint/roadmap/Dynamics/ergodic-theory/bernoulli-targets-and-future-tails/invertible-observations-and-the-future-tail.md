# Invertible observations and the future tail

After $n$ steps of a noninvertible transformation, some events about the starting point can no longer be read from the current state. Which events can still be read after *every* number of steps? Let $T$ preserve a probability on $(X,\mathcal B,\mu)$. Work in its measure algebra $\mathfrak B$, so events equal almost everywhere are the same. Write $U[B]=[T^{-1}B]$ for pullback, not for a pointwise inverse. It is injective since it preserves the measure of each symmetric difference.

## Expansion

- Define the future tail of the whole system by $\mathfrak D=\bigcap_{n\ge0}U^n\mathfrak B$. Membership means that for each $n$ the event agrees modulo null sets with the pullback of some event at time $n$; the representative can depend on $n$. Prove $U\mathfrak D=\mathfrak D$. Indeed, if $b\in\mathfrak D$, write $b=Uc$; membership of $b$ in $U^{n+1}\mathfrak B$ and injectivity force $c\in U^n\mathfrak B$ for every $n$. Thus $\mathfrak D$ is the largest sub-σ-algebra on which pullback acts bijectively: every such subalgebra lies in each $U^n\mathfrak B$.
- Let $\pi$ be a measure-preserving a.e. intertwiner from $T$ to an automorphism $S$ modulo zero. For a target event $B$, the class of $\pi^{-1}B$ is $U^n[\pi^{-1}(S^n B)]$ for every $n$: take $S^n B$ on the invertible conull model and iterate the intertwining relation. Hence every invertible factor pulls back inside $\mathfrak D$. In particular, **exactness**, meaning that $\mathfrak D$ consists just of the null and conull classes, excludes any invertible target with an event of probability strictly between zero and one. This is a claim about event algebras, not the construction of a space of histories.
- Compute $U^n\mathfrak B$ on the finite one-sided iid shift: it consists of the classes represented by events in the coordinates $j\ge n$, since dropping the first $n$ letters pulls the coordinate generators back to precisely these generators. If $b\in\mathfrak D$, its representative from beyond the end of any fixed cylinder is independent of that cylinder. Independence is unchanged by null modifications and extends from cylinders to the whole product σ-algebra. Taking the other event to be $b$ gives $\mu(b)=\mu(b)^2$. This proves exactness even for the completed event algebras; it does not assert that every point-set tail event is literally empty or the whole space.
- Apply this to a law with at least two positive masses. The one-sided shift is ergodic, has entropy $H(p)>0$, and is itself a one-sided iid factor. Yet it cannot map as a measured factor onto **any** nontrivial bilateral Bernoulli shift, even one with the very same law. Conversely the map from bilateral paths to nonnegative-time paths does preserve product law and intertwine. An invertible extension therefore does not reverse the direction of the factor map.

For an automorphism, $U\mathfrak B=\mathfrak B$: its **whole-system** future tail is the entire algebra. The decreasing family in the invertible Kolmogorov (K) condition instead starts at a chosen subalgebra $\mathfrak C$, with $U\mathfrak C\subseteq\mathfrak C$, trivial $\bigcap_n U^n\mathfrak C$, and $\bigvee_{n\ge0}U^{-n}\mathfrak C=\mathfrak B$. The difference is which algebra one starts shrinking. Neither exactness of an endomorphism nor calculation of a generator's entropy is a theorem constructing an invertible Bernoulli factor.

## Depends on

- [One-sided shift](../mixing/shift.md) and [two-sided shift](../mixing/two-sided-shift.md)
- [Invertibility modulo null sets](../kolmogorov-sinai-entropy/is-isomorphic-mod0.md)

## Proof depends on

- [Iteration of a.e. semiconjugacy](../kolmogorov-sinai-entropy/iterate-comp-ae-eq.md)
- [Cylinders versus the remote coordinates](../mixing/measure-cylinder-inter-preimage-iterate.md) and [extension to the generated σ-algebra](../../../MeasureTheory/measurable-spaces/pi-systems-and-the-theorem/dynkin-s-pi-lambda-theorem/induction-on-inter.md)
- [Ergodicity of the one-sided iid shift](../mixing/ergodic-shift.md) and [its entropy](../kolmogorov-sinai-entropy/ks-entropy-bernoulli-shift.md)

## Sources

- Y. Benoist and F. Paulin, [*Systèmes dynamiques élémentaires*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_sysdyn.pdf), §§2.1–2.3, Corollary 2.3 and Proposition 2.4, pp. 8–10 (coordinate cylinders, product laws and shift preimages). The maximality and obstruction above follow directly by pullback and independence.
- F. Paulin, [M2 course on ergodic theory and dynamical systems](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_TheoErgSysDynM2.pdf), 2026–27, §5.2, formula (63) and Theorem 5.6, pp. 131–132; E.37 and E.40, pp. 139–140, and §5.5, pp. 142–143. The hint for E.37 concerns generation by forward observations of an invertible map, not independent observations. E.40 asks about a Kolmogorov filtration; the worked answer at the end of the chapter is for E.39, not E.40.
