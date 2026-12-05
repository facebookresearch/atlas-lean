# Testing ergodicity with visit frequencies

For a probability-preserving map $T$, the average of the numbers $\mu(B\cap T^{-k}A)$ has a direct interpretation: it integrates the visit frequency of $A$ over starting points in $B$. Ergodicity means that these averages tend to $\mu(B)\mu(A)$ for every pair of events. It does **not** mean that positive and negative deviations must become small separately. The same visit records can distinguish two ergodic laws of one map without any topological assumptions on the phase space.

## Depends on

- [Ergodicity as triviality of invariant events](../../not-yet-classified/ergodic-structure/ergodic-iff-invariants-trivial.md) supplies the zero-or-one test.
- [Weak mixing for an automorphism](../genericity-of-weak-mixing/is-weakly-mixing.md) places an absolute value inside the average; this is the stronger test distinguished below.

## Proof depends on

- [The pointwise theorem for an ergodic probability](../birkhoff-ergodic-theorem/birkhoff-pointwise-ergodic.md) identifies the frequency of a fixed event under each ergodic law.
- [The finite-measure conditional-expectation formula](../birkhoff-ergodic-theorem/tendsto-birkhoff-average-cond-exp-ae.md) identifies the almost-sure limit for indicators.
- [The mean theorem in real $L^2$](../von-neumann-mean-ergodic-theorem/tendsto-birkhoff-average-koopman.md) gives convergence against square-integrable tests.
- [The ergodic $L^1$ mean theorem](../birkhoff-ergodic-theorem/birkhoff-ergodic-theorem-l1.md) gives the forward norm implication for every real integrable observable.
- [Dynkin's $\pi$–$\lambda$ theorem](../../../MeasureTheory/measurable-spaces/pi-systems-and-the-theorem/dynkin-s-pi-lambda-theorem/induction-on-inter.md) extends the event-pair identity from generating classes, one coordinate at a time. The error from a disjoint-union tail is uniformly bounded by its marginal mass.
- [Contraction of differences of $L^1$ averages](../birkhoff-ergodic-theorem/integral-norm-birkhoff-average-sub-le.md) extends a norm test from a dense linear span.

## Expansion

1. Prove the positive-hit criterion: ergodicity is equivalent to $\bigcup_{k\ge0} T^{-k}A$ having full measure for each $A$ of positive measure, or equivalently to some $\mu(B\cap T^{-k}A)>0$ for every pair $A,B$ of positive measure. The sweep and its preimage have the same measure, and the latter is contained in the former.
2. For $C_n(A,B)=n^{-1}\sum_{k<n}\mu(B\cap T^{-k}A)$, prove that $C_n(A,B)\to\mu(A)\mu(B)$ for all events is equivalent to ergodicity. Even $C_n(A,A)\to\mu(A)^2$ for every $A$ suffices: test an invariant event. Conversely integrate the almost-sure limit of $A_n1_A$ over $B$.
3. It suffices to check the pair test on a generating $\pi$-system in each coordinate; the two systems need not coincide. Adjoin the whole space for free, then extend in each coordinate by measure approximation or the monotone class theorem. For real $L^2$ observables the corresponding test is $\int h A_n g\,d\mu\to(\int h\,d\mu)(\int g\,d\mu)$; it suffices to take $g,h$ from families with dense linear spans, by the uniform $L^2$ bound.
4. Prove that $T$ is ergodic if and only if, **for each** real $g\in L^1$, $A_ng(x)\to\int g\,d\mu$ for almost every $x$. The exceptional set may depend on $g$. The pointwise ergodic theorem gives one direction; for the other use $g=1_E$ for an invariant event $E$.
5. Separately, characterise ergodicity by $\|A_ng-\int g\,d\mu\|_1\to0$ on a family with dense linear span in $L^1$. Use norm convergence in the ergodic case; in the converse extend by linearity and contraction and test invariant indicators. This is convergence of numbers in a norm estimate, not an almost-everywhere assertion about a starting point.
6. On the equiprobable two-point cycle let $A=B$ be one state. The deviations $\mu(B\cap T^{-k}A)-\mu(A)\mu(B)$ alternate between $1/4$ and $-1/4$. Their means tend to zero but their absolute values do not; ordinary Cesàro cancellation is not weak mixing.
7. If $\mu$ and $\nu$ are distinct invariant ergodic probabilities for the same measurable map, choose one $A$ with $\mu(A)\ne\nu(A)$. The measurable set on which the frequency of $A$ tends to $\mu(A)$ has full $\mu$-measure and zero $\nu$-measure. Thus the laws are mutually singular; no intersection of exceptional sets over all measurable $A$ is required.

## Sources

- Frédéric Paulin, [*Introduction à la théorie ergodique et aux systèmes dynamiques topologiques et différentiables*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_TheoErgSysDynM2.pdf#page=66), preliminary 2026–27 course, E.13–14 and E.15(3), pp. 66–67; solutions pp. 71–74 (hit, density, pointwise and correlation criteria; comparison of invariant probabilities).
- Yves Benoist and Frédéric Paulin, [*Systèmes dynamiques élémentaires*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_sysdyn.pdf#page=34), E.4.15, E.4.17(4) and E.4.20–21, pp. 34–35.
- Université Paris-Saclay, 2024–25 M2, [*Ergodicity, Birkhoff’s Theorem, Kingman and Oseledets’ Theorems*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/TD2_TheoErg2024_en.pdf), TD 2, exercises 1 and 3, p. 1 ([French version](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/TD2_TheoErg2024.pdf)).
