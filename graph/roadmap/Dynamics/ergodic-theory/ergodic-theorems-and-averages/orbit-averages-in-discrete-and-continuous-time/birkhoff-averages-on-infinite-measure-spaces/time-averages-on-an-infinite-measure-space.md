# Time averages on an infinite measure space

Let $T$ be a measurable transformation preserving a $\sigma$-finite measure $\mu$, and put $A_n f=n^{-1}\sum_{k=0}^{n-1}f\circ T^k$ for $n\ge1$. For a real $f\in L^1(\mu)$ the averages still have a finite almost-everywhere limit $P f$. What may fail is the recovery of the total integral. Equality of integrals holds on each invariant set of finite measure; the whole space need not be such a set.

## Depends on

- [A $\sigma$-finite measure](../../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/sigma-finite.md)
- [Birkhoff averages and their upper limit](../../birkhoff-ergodic-theorem/f-star.md)
- [Invariant sets of a map](../../birkhoff-ergodic-theorem/is-invariant-set.md)

## Proof depends on

- [Maximal ergodic lemma for an arbitrary invariant measure](set-integral-birkhoff-sum-sup-nonneg.md)
- [Integrals of the Birkhoff limit over an invariant set of finite measure](integral-over-a-finite-invariant-set.md)
- [The first Borel–Cantelli lemma](../../../../../Probability/foundations/independence-and-zero-one-laws/borel-cantelli-lemmas/first-borel-cantelli-lemma/measure-limsup-at-top-eq-zero.md)
- [The finite-maximum comparison on its positive set](../../maximal-birkhoff/max-birkhoff-le-add-of-pos.md)
- [Dominated convergence for nonnegative functions](../../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/tendsto-lintegral-of-dominated-convergence.md)
- [Finite-measure pointwise convergence](../../birkhoff-ergodic-theorem/tendsto-birkhoff-average-ae.md)
- [Integration of the limit on invariant sets](../../birkhoff-ergodic-theorem/set-integral-birkhoff-limit.md)
- [Contraction of differences of averages in $L^1$](../../birkhoff-ergodic-theorem/integral-norm-birkhoff-average-sub-le.md)
- [Fatou's lemma](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/fatou-s-lemma/fatou-lemma.md)
- [The Hilbert-space mean ergodic theorem](../../von-neumann-mean-ergodic-theorem/tendsto-birkhoff-average-koopman.md)
- [One-step shift of a Birkhoff average](birkhoff-average-one-step-shift.md)

## Expansion

The statement still needs settled sources when $\mu(X)=\infty$. A good expansion adds:

- a settled source whose printed proof gives the almost-everywhere limit $P f$ when $\mu(X)=\infty$. Benoist and Paulin's Théorème 4.3(i) and Paulin's Théorème 2.2(1) state it for every measure space, but their proofs apply the [maximal ergodic lemma](set-integral-birkhoff-sum-sup-nonneg.md) to $f-\beta$ and $\alpha-f$ on the set where $\liminf_n A_n f < \alpha < \beta < \limsup_n A_n f$ without showing that this set has finite measure;
- a settled source for an example in which $P f$ does not recover $\int f\,d\mu$; neither source gives one;
- a page for $g(T^n x)/n\to0$ almost everywhere for $g\in L^1(\mu)$, which two pages of the parent folder use. The [finite-measure case](../../kingman-s-subadditive-ergodic-theorem/tendsto-comp-div-at-top.md) has its own page, and Paulin's Lemme 2.10 (pp. 51–52) states it for a probability measure.

Two related statements appear in the sources only as exercises: for a measurable map whose preimages of null sets are null, every almost-everywhere invariant function $X\to\mathbb C$ agrees almost everywhere with a function invariant at every point (Benoist and Paulin, E.4.14, p. 33); and $\|P f\|_{L^2}\le\|f\|_{L^2}$ for $f\in L^2(\mu)$ (Benoist and Paulin, E.4.17(1), p. 34, whose hint on p. 36 says to repeat the arguments of the proof of convergence in $L^1$; Paulin, E.15(1), p. 67, whose solution on p. 73 says only that the proof is similar to the case of $L^1$).

The [one-step shift identity](birkhoff-average-one-step-shift.md) records the invariance calculation from Benoist and Paulin's proof of Théorème 4.3(ii), p. 30.

## Sources

- Yves Benoist and Frédéric Paulin, [*Systèmes dynamiques élémentaires*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_sysdyn.pdf#page=29), course notes, version of February 2010, §4.2, Théorème 4.3, p. 29, with its proof, pp. 30–31, and Lemme 4.5, p. 30; E.4.14, p. 33; E.4.17(1), p. 34, with its hint in §4.5, p. 36.
- Frédéric Paulin, [*Introduction à la théorie ergodique et aux systèmes dynamiques topologiques et différentiables*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_TheoErgSysDynM2.pdf#page=40), preliminary 2026–27 course, version of 27 November 2026, §2.2, Théorème 2.2, pp. 40–41, Lemme 2.3, p. 42, and the proof, pp. 42–43; Lemme 2.10, pp. 51–52; E.15(1), p. 67, with its solution, p. 73.
