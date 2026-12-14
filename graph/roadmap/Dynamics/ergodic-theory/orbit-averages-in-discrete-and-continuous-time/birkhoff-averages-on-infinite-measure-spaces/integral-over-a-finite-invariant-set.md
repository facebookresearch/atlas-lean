# Integrals of the Birkhoff limit over an invariant set of finite measure

Let $(X, \mathcal{B}, \mu)$ be a measure space, where $\mu(X)$ may be infinite and $\mu$ need not be $\sigma$-finite, let $T : X \to X$ be a measurable map preserving $\mu$, that is, $\mu(T^{-1}(B)) = \mu(B)$ for every $B \in \mathcal{B}$, and let $f : X \to \mathbb{R}$ be $\mu$-integrable. For $n \ge 1$ write

$$A_n f(x) = \frac{1}{n} \sum_{k=0}^{n-1} f(T^k x).$$

Let $E \in \mathcal{B}$ satisfy $T^{-1}(E) = E$ and $\mu(E) < \infty$. Then for $\mu$-almost every $x \in E$ the limit $\tilde f(x) = \lim_{n \to \infty} A_n f(x)$ exists in $\mathbb{R}$, the function $\tilde f$, defined $\mu$-almost everywhere on $E$, is integrable on $E$, and

$$\int_E f \, d\mu = \int_E \tilde f \, d\mu.$$

Here $\int_E$ is the integral against the restriction of $\mu$ to $E$. The page assumes that $f$ is real-valued.

## Depends on

- [Invariant set of a map](../../birkhoff-ergodic-theorem/is-invariant-set.md)
- [Upper limit of Birkhoff averages](../../birkhoff-ergodic-theorem/f-star.md)
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Measure-preserving maps restricted to a preimage](restrict-preimage.md)
- [Birkhoff averages converge almost everywhere to the Birkhoff limit](../../birkhoff-ergodic-theorem/tendsto-birkhoff-average-ae.md)
- [Integrability of the Birkhoff limit](../../birkhoff-ergodic-theorem/integrable-birkhoff-limit.md)
- [Birkhoff limit preserves integrals over invariant sets](../../birkhoff-ergodic-theorem/set-integral-birkhoff-limit.md)
- [Birkhoff averages preserve the integral](../../birkhoff-ergodic-theorem/integral-birkhoff-average-of-measure-pre.md)

## Remarks

The page adds the assumption that $f$ is real-valued: Benoist and Paulin state Théorème 4.3 "Pour tout $\varphi$ dans $L^1(X, \mu)$" (p. 29), and Paulin states Théorème 2.2 "Pour tout $f$ dans $L^1(X, \mu)$" (p. 40).

## Sources

- Yves Benoist and Frédéric Paulin, [*Systèmes dynamiques élémentaires*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_sysdyn.pdf#page=29), course notes, version of February 2010, §4.2, Théorème 4.3(i) and (iii)–(v), p. 29, with the proof of (v), p. 31.
- Frédéric Paulin, [*Introduction à la théorie ergodique et aux systèmes dynamiques topologiques et différentiables*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_TheoErgSysDynM2.pdf#page=40), preliminary 2026–27 course, version of 27 November 2026, §0.2, the restriction of a measured dynamical system to an invariant set, p. 15; §2.2, Théorème 2.2(1) and (3)–(5), pp. 40–41, with the proof of (5), p. 43.
