# Time averages on an infinite measure space

Let $T$ be a measurable transformation preserving a $\sigma$-finite measure $\mu$, and put $A_n f=n^{-1}\sum_{k=0}^{n-1}f\circ T^k$ for $n\ge1$. For a real $f\in L^1(\mu)$ the averages still have a finite almost-everywhere limit $P f$. What may fail is the recovery of the total integral. Equality of integrals holds on each invariant set of finite measure; the whole space need not be such a set.

The useful finite pieces depend on the observable. Let $r=\limsup_n|A_n f|$. The [sublinear endpoint estimate in finite measure](../kingman-s-subadditive-ergodic-theorem/tendsto-comp-div-at-top.md) has a summable-tail proof that still works in infinite measure. Shifting the sum one place therefore does not affect $r$ almost everywhere. The sets $\{r>1/j\}$ are therefore invariant modulo null sets. They also have finite measure, by a maximal estimate. Applying the finite-measure theorem with the measure restricted to each piece leaves just $\{r=0\}$, where the averages already converge to zero.

## Depends on

- [A $\sigma$-finite measure](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/sigma-finite.md) admits a countable cover by sets of finite measure; these need not themselves be invariant.
- [Birkhoff averages and their upper limit](../birkhoff-ergodic-theorem/f-star.md): the windows here start at time zero and have positive integer length.
- [Invariant sets of a map](../birkhoff-ergodic-theorem/is-invariant-set.md): for restriction of the measure it suffices that the set and its preimage agree modulo a null set.

## Proof depends on

- [The first Borel–Cantelli lemma](../../../Probability/foundations/borel-cantelli-lemmas/first-borel-cantelli-lemma/measure-limsup-at-top-eq-zero.md) turns a summable sequence of endpoint tails into an almost-sure estimate.
- [The finite-maximum comparison on its positive set](../../not-yet-classified/maximal-birkhoff/max-birkhoff-le-add-of-pos.md) bounds $m_N$ there by $|f|-a+m_N\circ T$ without requiring the constant offset to be integrable.
- [Dominated convergence for nonnegative functions](../../../MeasureTheory/integration/dominated-convergence-theorem/tendsto-lintegral-of-dominated-convergence.md) applies to the absolute error for bounded data on a finite restriction.
- [Finite-measure pointwise convergence](../birkhoff-ergodic-theorem/tendsto-birkhoff-average-ae.md) applies to the restricted measures.
- [Integration of the limit on invariant sets](../birkhoff-ergodic-theorem/set-integral-birkhoff-limit.md) gives the local integral identity.
- [Contraction of differences of averages in $L^1$](../birkhoff-ergodic-theorem/integral-norm-birkhoff-average-sub-le.md) permits bounded approximation on finite pieces.
- [Fatou's lemma](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/fatou-s-lemma/fatou-lemma.md) bounds the norm of the limit.
- [The Hilbert-space mean ergodic theorem](../von-neumann-mean-ergodic-theorem/tendsto-birkhoff-average-koopman.md) identifies the pointwise limit for real $L^2$ data.

## Expansion

1. For $g\in L^1(\mu)$ prove $g(T^n x)/n\to0$ almost everywhere. For $a>0$ the sum of the measures of $\{|g\circ T^n|\ge na\}$, $n\ge1$, is at most $\|g\|_1/a$, by counting the positive integers below $|g(x)|/a$ and using invariance.
2. For $a>0$ show $a\mu\{\sup_{n\ge1}A_n|f|>a\}\le\|f\|_1$ without assuming the constant $a$ is integrable. Set $m_0=0$, $m_N=(|f|-a+m_{N-1}\circ T)^+$. This integrable positive maximum increases with $N$. On $D_N=\{m_N>0\}$ some average up to time $N$ exceeds $a$, so $D_N$ has finite measure by a finite union bound. Integrate $(|f|-a)1_{D_N}\ge m_N-m_N\circ T$ and pass to the union.
3. Show that $r$ is invariant almost everywhere using $A_n f\circ T-A_n f=(f\circ T^n-f)/n$. For every integer $j\ge1$ the finite measure $\mu|_{\{r>1/j\}}$ is preserved by $T$. Localise as above to obtain $A_nf\to P f$ almost everywhere, with $P f$ invariant and $\|P f\|_1\le\|f\|_1$.
4. If $E$ agrees with $T^{-1}E$ modulo null sets and $\mu(E)<\infty$, prove convergence in $L^1(\mu|_E)$ and $\int_E P f\,d\mu=\int_E f\,d\mu$. Treat bounded data by dominated convergence on $E$, then use truncation and contraction for the restricted measure.
5. If $T$ is ergodic and $\mu(X)=\infty$, the invariant integrable function $P f$ must be zero almost everywhere. On $\mathbb Z$ with counting measure and $T(k)=k+1$, take $f=1_{\{0\}}$: $A_nf$ has value $1/n$ at exactly $n$ sites, so its pointwise limit has lost the entire integral and convergence is not in $L^1$. By contrast, the identity on an infinite space fixes every integrable observable.
6. For real $f\in L^2(\mu)$, not necessarily in $L^1(\mu)$, obtain almost-everywhere convergence to the invariant Hilbert-space projection. Approximate in $L^2$ by $L^1\cap L^2$ functions and use $|A_n h|^2\le A_n|h|^2$: the maximal error exceeds $a$ on a set of measure at most $\|h\|_2^2/a^2$. Choose summably small errors to transfer pointwise convergence, then identify the limit by $L^2$ convergence.
7. Choose an everywhere-invariant representative of the limit. More generally let $T$ be measurable and **nonsingular**, meaning that the preimage of each measurable null set is null. If $h:X\to\mathbb C$ satisfies $h\circ T=h$ off a measurable null set $N$, define $h_*(x)$ as the eventual value of the sequence $h(T^n x)$ when that sequence is eventually constant, and as zero otherwise. Removing the first term changes neither the test nor the eventual value, so $h_*\circ T=h_*$ at every point. Off $\bigcup_{n\ge0}T^{-n}N$ all terms equal $h(x)$, hence $h_*=h$ almost everywhere. If $h$ is measurable, the event that the sequence is constant from index $m$ on is a countable intersection of measurable equality sets; choosing the first such $m$ makes $h_*$ measurable. Apply this to any measurable version of $P f$. This choice of representative does not require ergodicity or finite mass.

## Sources

- Yves Benoist and Frédéric Paulin, [*Systèmes dynamiques élémentaires*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_sysdyn.pdf#page=29), Théorème 4.3, pp. 29–30; E.4.14, p. 33 (everywhere-invariant version under a nonsingular map); E.4.17(1), p. 34.
- Frédéric Paulin, [*Introduction à la théorie ergodique et aux systèmes dynamiques topologiques et différentiables*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_TheoErgSysDynM2.pdf#page=40), preliminary 2026–27 course, §2.2, Théorème 2.2 and Lemme 2.3, pp. 40–43; Lemme 2.10, pp. 51–52; E.15(1), pp. 67, 73. The finite-layer argument and counting-measure example above make explicit where finite mass enters.
