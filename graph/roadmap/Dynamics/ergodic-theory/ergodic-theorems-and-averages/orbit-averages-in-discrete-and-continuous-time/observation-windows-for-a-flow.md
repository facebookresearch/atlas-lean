# Observation windows for a measurable flow

Suppose $(t,x)\mapsto\phi_t x$ is a jointly measurable flow on a $\sigma$-finite measure space $(X,\mathcal B,\mu)$ and every $\phi_t$ preserves $\mu$. For an integrable real observable $f$, an observer who records the entire interval $[0,R]$ gets the mean

$$B_R f(x)=\frac1R\int_0^R f(\phi_t x)\,dt,\qquad R>0.$$

Sampling $f$ only at integer times can give a different answer. The correct observable for the time-one map $T=\phi_1$ is the integral over **one full unit** of the orbit. With that change of observable the discrete theorem gives the limit for every growing real window, not just along the integers. The forward argument also works for a jointly measurable measure-preserving semiflow, where only nonnegative times are available.

## Depends on

- [Time averages on a $\sigma$-finite space](birkhoff-averages-on-infinite-measure-spaces/time-averages-on-an-infinite-measure-space.md): the integer-time formula uses its discrete averages; the final fractional block uses its sublinear endpoint estimate.

## Proof depends on

- [Tonelli's theorem](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/lintegral-lintegral-swap.md) integrates the absolute value over times and starting points.
- [Fubini's theorem](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md) interchanges these integrations for the signed observable.
- [Integration of discrete time averages on invariant sets](../birkhoff-ergodic-theorem/set-integral-birkhoff-limit.md) identifies the limit after restriction to a finite invariant measure.
- [Finite-measure norm convergence of flow averages](finite-measure-norm-convergence-of-flow-averages.md): gives norm convergence in finite total mass once the almost-everywhere limit is known.

## Expansion


1. Choose a measurable representative of $f$. Show that $t\mapsto f(\phi_t x)$ is locally integrable for almost all $x$ and that changing representatives leaves the integrals on all bounded time intervals unchanged for almost all $x$. Integrate the absolute value over integer-length strips first and use a countable exhaustion.
2. Write $F(x)=\int_0^1 f(\phi_s x)\,ds$ and $G(x)=\int_0^1|f(\phi_s x)|\,ds$. Show $|F|\le G$, $\int G\,d\mu=\|f\|_1$, and $B_N f=A_N^T F$ almost everywhere for every positive integer $N$, by cutting the orbit into unit intervals.
3. For $N=\lfloor R\rfloor\ge1$, show $|R B_R f-N B_N f|\le G(T^N x)$. Since $G(T^N x)/N\to0$ almost everywhere, prove that $B_R f$ has the same finite limit $L$ as the integer windows when real $R\to\infty$, with $\|L\|_1\le\|f\|_1$.
4. For each fixed $s\ge0$ show $L\circ\phi_s=L$ almost everywhere: the shifted integral differs only on an initial strip and a final strip of length $s$, and finitely many adjacent unit blocks at the far end are $o(R)$. For a flow this also gives invariance for each negative $s$. This conclusion does not require $T$ to be ergodic.
5. On a set $E$ with finite measure and $\mu(\phi_t^{-1}E\triangle E)=0$ for every time $t$, prove convergence in $L^1(\mu|_E)$ and $\int_E L\,d\mu=\int_E f\,d\mu$. In finite total mass identify $L=\mathbb E[f\mid\mathcal I_\phi]$, where $\mathcal I_\phi$ consists of sets invariant modulo null sets under **each** time map. For an ergodic probability flow this is the constant $\int f\,d\mu$.
6. For the unit-speed flow on $\mathbb R/\mathbb Z$ with Haar probability, $T$ is the identity but the full flow is ergodic. Compute $F(x)=\int f\,d\mu$ for one circuit; contrast the integer samples of a nonconstant continuous $f$, which never change from $f(x)$, with its continuous-time means.

For the finite-total-mass flow case of step 5, apply [Finite-measure norm convergence of flow averages](finite-measure-norm-convergence-of-flow-averages.md) once step 3 gives the almost-everywhere limit. For an invariant set of finite measure, verify preservation of the restricted measure; for a semiflow, justify the norm-convergence step without using negative times.

## Sources

- Yves Benoist and Frédéric Paulin, [*Systèmes dynamiques élémentaires*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_sysdyn.pdf#page=34), Exercice E.4.17(2), p. 34 (the probability semiflow formulation).
- Frédéric Paulin, [*Introduction aux systèmes dynamiques topologiques et différentiables*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_SysDynM2.pdf#page=16), 2022–23 M2 course, Théorème 1.7, pp. 16–17 (integral windows and finite-measure norm convergence).
- Frédéric Paulin, [*Introduction à la théorie ergodique et aux systèmes dynamiques topologiques et différentiables*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_TheoErgSysDynM2.pdf#page=40), preliminary 2026–27 course, chapter 0 p. 10 (joint measurability and preservation), §0.2 pp. 15–16 (invariance modulo null sets at each time), and §2.2, Théorème 2.2 with its invariant-algebra discussion, pp. 40–42. The unit-block proof gives the stated forward $\sigma$-finite semiflow extension.
