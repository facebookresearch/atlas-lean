# Full support, dense orbits and open-set hitting times

A full-support Borel probability $\mu$ on a topological space $X$ gives positive mass to every nonempty open set. This turns two measure-theoretic statements into different conclusions about a continuous map $T:X\to X$ preserving $\mu$. Ergodicity makes almost every orbit visit every member of a countable base. Mixing instead gives a statement about **when** an orbit can pass between two prescribed open sets. Write $H(U,V)=\{n\ge1:U\cap (T^n)^{-1}V\ne\varnothing\}$. Membership can be witnessed by a different starting point for each $n$.

## Expansion

1. **One conull set of visiting points.** If $T$ is ergodic and $X$ has a countable base $\mathcal B$ of nonempty opens, there is a set of full measure on which, simultaneously for every $B\in\mathcal B$, the proportion of $0\le j<N$ with $T^jx\in B$ tends to $\mu(B)>0$. Apply the pointwise ergodic theorem to each indicator and take the countable intersection. No simultaneous frequency equality for every Borel set is needed.
2. **Dense positive tails and transitivity.** Each such $x$ visits every basis open infinitely often. Hence every tail $\{T^jx:j\ge m\}$ is dense, in particular the positive orbit is dense for almost every starting point. For nonempty opens $U,V$, choose such a point in $U$, using $\mu(U)>0$; its arbitrarily late visits to $V$ give arbitrarily large times in $H(U,V)$ and in particular topological transitivity. This needs neither compactness nor uniqueness of the invariant law; it is not an assertion about every orbit.
3. **Density-one hits under weak mixing.** For a fixed pair of nonempty opens put $b=\mu(U)\mu(V)>0$ and $d_n=\mu(U\cap (T^n)^{-1}V)-b$. If $T$ is weakly mixing (absolute deviations have Cesàro mean zero for every measurable pair), every missed time contributes $b$ to $|d_n|$. The fraction of missed times among $1,\ldots,N$ is therefore at most $\sum_{n=1}^N|d_n|/(Nb)$, tending to zero. Thus $H(U,V)$ has natural density one. This bound is for the given open pair; density one permits infinitely many exceptions.
4. **Eventual hits under strong mixing.** If $T$ is mixing, the intersection mass tends to $b$, so it is greater than $b/2$ at every sufficiently large integer time. In particular $T^n(U)\cap V\ne\varnothing$ at all such times: $T$ is topologically mixing. The threshold depends on $U,V$. This last argument and the density-one argument test opens directly and need no countability hypothesis. Neither is just the assertion that there exists a hitting time.

## Depends on

- [Natural density](../../../../NumberTheory/additive-number-theory/natural-and-logarithmic-density/has-density.md) of hitting times is relative to all natural numbers. Counting from $1$ through $N$ rather than $0$ through $N-1$ changes the fraction by at most $1/N$.
- [The Borel sigma-algebra](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md) makes open-set indicators measurable.
- [Topological bases](../../../../Topology/topological-spaces/topological-bases-and-countability-axioms/basis-topology-open-iff-union-of-basis-elements.md) specify the family in the simultaneous visit theorem.
- [Strong mixing](../is-mixing.md) gives the pointwise two-event limit.
- [Weak mixing for automorphisms](../../genericity-of-weak-mixing/is-weakly-mixing.md) uses the absolute-mean convention; the event estimate here also works for a noninvertible map satisfying that condition.

## Proof depends on

- [Birkhoff's pointwise theorem for an ergodic probability](../../ergodic-theorems-and-averages/birkhoff-ergodic-theorem/birkhoff-pointwise-ergodic.md) applied to an indicator.
- [Density tested on nonempty basis elements](../../../../Topology/topological-spaces/topological-bases-and-countability-axioms/dense-iff-meets-nonempty-basis-elements.md) applies to each orbit tail.

## Sources

- Yves Benoist and Frédéric Paulin, [*Systèmes dynamiques élémentaires*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_sysdyn.pdf), Proposition 4.2, p. 28 (separable metric case), and E.6.29, p. 54 (open-set mixing in the compact metrizable setting).
- Frédéric Paulin, [*Introduction aux systèmes dynamiques topologiques et différentiables*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_SysDynM2.pdf), preliminary M2 course, 2022–23, E.1, pp. 17–18 and solution p. 29; E.13, p. 56 and solution p. 63. The second proof uses positivity of the limiting mass, not compactness.
- Frédéric Paulin, [*Introduction à la théorie ergodique et aux systèmes dynamiques topologiques et différentiables*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_TheoErgSysDynM2.pdf), preliminary M2 course, 2026–27, E.16, p. 67 and solution p. 74; E.67, p. 199. The solution constructs a conull set by infinite visits; the frequency version above uses Theorem 2.2, pp. 40–43. The density-one open-pair estimate follows from the weak-mixing condition in E.24, pp. 90–91.
- Université Paris-Saclay, M2 AAG et MdA, topological dynamics *TD 1*, 2024–25, [French](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/TD1SysDyn2024.pdf) and [English](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/TD1SysDyn2024_en.pdf), exercise 2, p. 1.
