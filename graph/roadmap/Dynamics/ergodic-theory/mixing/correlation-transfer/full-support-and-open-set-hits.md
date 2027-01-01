# Full support, dense orbits and open-set hitting times

A full-support Borel probability $\mu$ on a topological space $X$ gives positive mass to every nonempty open set. This turns two measure-theoretic statements into different conclusions about a continuous map $T:X\to X$ preserving $\mu$. Ergodicity makes almost every orbit visit every member of a countable base. Mixing instead gives a statement about **when** an orbit can pass between two prescribed open sets. Write $H(U,V)=\{n\ge1:U\cap (T^n)^{-1}V\ne\varnothing\}$. Membership can be witnessed by a different starting point for each $n$.

## Expansion

1. **Simultaneous visit frequencies.** Infinite visits alone do not determine the frequency. If $T$ is ergodic, for a countable base $\mathcal B$ of nonempty opens, apply the pointwise ergodic theorem to the indicator of each $B\in\mathcal B$ and intersect the resulting sets of full measure. On that one set, for every $B\in\mathcal B$, the fraction of integers $0\le j<N$ with $T^j(x)\in B$ tends to $\mu(B)>0$. No simultaneous assertion over all Borel sets is required.
2. **Unbounded hits from dense tails.** Under the same ergodicity and countable-base assumptions, for nonempty opens $U,V$, the full-measure set of points with dense tails meets $U$ because $\mu(U)>0$. Choose a point in the intersection. Each of its tails meets $V$, so $H(U,V)$ contains arbitrarily large positive integers; in particular, $T$ is topologically transitive in the forward open-set sense. This uses neither compactness nor uniqueness of the invariant probability and does not assert that every orbit is dense.
3. **Density-one hits under weak mixing.** Fix nonempty opens $U,V$ and set $b=\mu(U)\mu(V)>0$ and $d_n=\mu(U\cap(T^n)^{-1}V)-b$ for positive integers $n$. At every missed time $|d_n|=b$. Thus for each positive integer $N$ the missed fraction is at most $(Nb)^{-1}\sum_{n=1}^N|d_n|$. Under the absolute Cesàro weak-mixing condition this bound tends to zero, giving natural density one for this pair. This needs no countable base and does not rule out infinitely many missed times.
4. **Eventual hits under strong mixing.** For each nonempty open pair $U,V$, strong mixing gives $\mu(U\cap(T^n)^{-1}V)\to\mu(U)\mu(V)=b>0$. The mass exceeds $b/2$ at all sufficiently large integer times, so $T^n(U)\cap V\ne\varnothing$ at every such time. This gives topological mixing, not just a single hit. The threshold can depend on the pair, and no countable base is required.

## Depends on


- [Natural density](../../../../NumberTheory/additive-number-theory/natural-and-logarithmic-density/has-density.md) of hitting times is relative to all natural numbers. Counting from $1$ through $N$ rather than $0$ through $N-1$ changes the fraction by at most $1/N$.
- [The Borel sigma-algebra](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md) makes open-set indicators measurable.
- [Topological bases](../../../../Topology/topological-spaces/topological-bases-and-countability-axioms/basis-topology-open-iff-union-of-basis-elements.md) specify the family in the simultaneous visit theorem.
- [Strong mixing](../is-mixing.md) gives the pointwise two-event limit.
- [Weak mixing for automorphisms](../../genericity-of-weak-mixing/is-weakly-mixing.md) uses the absolute-mean convention; the event estimate here also works for a noninvertible map satisfying that condition.
- [Full support of a Borel probability](full-support-borel-probability.md)

## Proof depends on


- [Birkhoff's pointwise theorem for an ergodic probability](../../ergodic-theorems-and-averages/birkhoff-ergodic-theorem/birkhoff-pointwise-ergodic.md) applied to an indicator.
- [Density tested on nonempty basis elements](../../../../Topology/topological-spaces/topological-bases-and-countability-axioms/dense-iff-meets-nonempty-basis-elements.md) applies to each orbit tail.
- [Almost-sure infinite visits to every basis open](infinite-visits-to-basis-opens.md)
- [Almost-sure density of every forward orbit tail](dense-forward-orbit-tails.md)

## Sources

- Yves Benoist and Frédéric Paulin, [*Systèmes dynamiques élémentaires*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_sysdyn.pdf), Proposition 4.2, p. 28 (separable metric case), and E.6.29, p. 54 (open-set mixing in the compact metrizable setting).
- Frédéric Paulin, [*Introduction aux systèmes dynamiques topologiques et différentiables*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_SysDynM2.pdf), preliminary M2 course, 2022–23, E.1, pp. 17–18 and solution p. 29; E.13, p. 56 and solution p. 63. The second proof uses positivity of the limiting mass, not compactness.
- Frédéric Paulin, [*Introduction à la théorie ergodique et aux systèmes dynamiques topologiques et différentiables*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_TheoErgSysDynM2.pdf), preliminary M2 course, 2026–27, E.16, p. 67 and solution p. 74; E.67, p. 199. The solution constructs a conull set by infinite visits; the frequency version above uses Theorem 2.2, pp. 40–43. The density-one open-pair estimate follows from the weak-mixing condition in E.24, pp. 90–91.
- Université Paris-Saclay, M2 AAG et MdA, topological dynamics *TD 1*, 2024–25, [French](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/TD1SysDyn2024.pdf) and [English](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/TD1SysDyn2024_en.pdf), exercise 2, p. 1.
