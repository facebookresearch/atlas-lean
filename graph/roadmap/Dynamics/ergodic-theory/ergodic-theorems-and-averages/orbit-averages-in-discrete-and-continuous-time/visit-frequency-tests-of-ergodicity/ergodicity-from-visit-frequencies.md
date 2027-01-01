# Testing ergodicity with visit frequencies

For a probability-preserving map $T$, the average of the numbers $\mu(B\cap T^{-k}A)$ has a direct interpretation: it integrates the visit frequency of $A$ over starting points in $B$. Ergodicity means that these averages tend to $\mu(B)\mu(A)$ for every pair of events. It does **not** mean that positive and negative deviations must become small separately. The same visit records can distinguish two ergodic laws of one map without any topological assumptions on the phase space.

## Depends on

- [Ergodicity as triviality of invariant events](../../../ergodic-structure/ergodic-iff-invariants-trivial.md) supplies the zero-or-one test.
- [Weak mixing for an automorphism](../../../genericity-of-weak-mixing/is-weakly-mixing.md) places an absolute value inside the average; this is the stronger test distinguished below.

## Proof depends on

- [Ergodicity as Cesàro mixing of events](ergodicity-and-cesaro-mixing-of-events.md): the averages tend to $\mu(A)\mu(B)$ for every pair of events exactly when $T$ is ergodic.
- [Distinct ergodic invariant probabilities are mutually singular](distinct-ergodic-invariant-probabilities-are-mutually-singular.md): the visit frequencies of one event separate two distinct ergodic invariant probabilities.
- [Ergodicity tested on almost-invariant events](ergodicity-on-almost-invariant-events.md)
- [Ergodicity tested by hits of events of positive measure](ergodicity-and-hits-of-positive-measure-events.md)
- [Almost-sure convergence of every Birkhoff average to the mean implies ergodicity](ergodicity-from-almost-sure-convergence-of-averages.md)
- [An invariant probability absolutely continuous with respect to an ergodic one equals it](absolutely-continuous-invariant-probability-of-an-ergodic-one.md)
- [The pointwise theorem for an ergodic probability](../../birkhoff-ergodic-theorem/birkhoff-pointwise-ergodic.md) identifies the frequency of a fixed event under each ergodic law.
- [The finite-measure conditional-expectation formula](../../birkhoff-ergodic-theorem/tendsto-birkhoff-average-cond-exp-ae.md) identifies the almost-sure limit for indicators.
- [The mean theorem in real $L^2$](../../von-neumann-mean-ergodic-theorem/tendsto-birkhoff-average-koopman.md) gives convergence against square-integrable tests.
- [The ergodic $L^1$ mean theorem](../../birkhoff-ergodic-theorem/birkhoff-ergodic-theorem-l1.md) gives the forward norm implication for every real integrable observable.
- [Dynkin's $\pi$–$\lambda$ theorem](../../../../../MeasureTheory/measurable-spaces/pi-systems-and-the-theorem/dynkin-s-pi-lambda-theorem/induction-on-inter.md) extends the event-pair identity from generating classes, one coordinate at a time. The error from a disjoint-union tail is uniformly bounded by its marginal mass.
- [Contraction of differences of $L^1$ averages](../../birkhoff-ergodic-theorem/integral-norm-birkhoff-average-sub-le.md) extends a norm test from a dense linear span.
- [Ergodicity of a circle rotation](../../../ergodicity-of-circle-maps/ergodicity-of-a-circle-rotation.md) gives the ergodic part of the circle example in the comparison with weak mixing.

## Expansion

The pages listed first under `## Proof depends on` settle the Cesàro form of ergodicity and the separation of two distinct ergodic invariant probabilities by visit frequencies. A good expansion adds, from sources that prove them:

1. The contrast with weak mixing in the statement: no page states that an ergodic map need not be weakly mixing, that is, that the Cesàro averages of $\lvert \mu(B \cap T^{-k}A) - \mu(A)\mu(B) \rvert$ need not tend to $0$. Lead: F. Paulin's notes (preliminary 2026–27 version), exercise E.49 (1), p. 164, with its solution on p. 170, which shows that an irrational rotation of the circle is not weakly mixing; Mathlib's `AddCircle.ergodic_add_left` states that a rotation of the circle by an element of infinite additive order is ergodic.
2. The Cesàro identity on two generating π-systems, Paulin's exercise E.13 (6), p. 66, which `stationary-laws-on-markov-paths.md` uses on cylinders: its solution, pp. 71–73, proves only the implication from ergodicity. Leads: K. Dajani and S. Dirksin, *A Simple Introduction to Ergodic Theory* (lecture notes dated December 18, 2008), Proposition 2.1.1, pp. 37–38, for one generating semi-algebra, through their Lemma 1.2.1, p. 9; Paulin's proof of Proposition 3.1, pp. 81–82, with Remark (vii), p. 81, for the analogous mixing identity.
3. The $L^2$ form, Paulin's exercise E.13 (9) and (10), p. 66: its solution proves (10) ⇒ (9) only by reference to the proof of Proposition 3.1 (p. 73), and its functions are complex-valued. Leads: the mean theorem in real $L^2$, listed above, and O. Sarig, *Lecture Notes on Ergodic Theory* (2023), Corollary 2.1 and Remark 3, p. 36, which derive the Cesàro identity for events from it.
4. The $L^1$ form on a family with dense span, Paulin's exercise E.13 (8), p. 66, printed with a quantifier over points beside an $L^1$ norm and read in its solution, p. 72, as $L^1$ convergence. That solution uses the $L^1$ convergence of Birkhoff averages to their almost-everywhere limit for a finite invariant measure (Paulin, Theorem 2.2 (4), p. 41), which no page states; it also uses the $L^1$ contraction and the almost-everywhere convergence listed above.
5. Birkhoff's pointwise theorem for complex-valued integrable functions (Paulin, Theorem 2.2 (6), p. 41, with the reduction to real and imaginary parts on p. 45), the converse of the almost-sure page in the source's form.

## Sources

- Frédéric Paulin, [*Introduction à la théorie ergodique et aux systèmes dynamiques topologiques et différentiables*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_TheoErgSysDynM2.pdf#page=66), preliminary 2026–27 course, E.13–14 and E.15(3), pp. 66–67; solutions pp. 71–74 (hit, density, pointwise and correlation criteria; comparison of invariant probabilities).
- Yves Benoist and Frédéric Paulin, [*Systèmes dynamiques élémentaires*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_sysdyn.pdf#page=34), E.4.15, E.4.17(4) and E.4.20–21, pp. 34–35.
- Université Paris-Saclay, 2024–25 M2, [*Ergodicity, Birkhoff’s Theorem, Kingman and Oseledets’ Theorems*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/TD2_TheoErg2024_en.pdf), TD 2, exercises 1 and 3, p. 1 ([French version](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/TD2_TheoErg2024.pdf)).
