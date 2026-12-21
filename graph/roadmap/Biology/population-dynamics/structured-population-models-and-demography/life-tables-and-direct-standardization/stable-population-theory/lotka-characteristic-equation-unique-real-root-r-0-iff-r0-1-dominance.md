# Lotka's characteristic equation

Let $\varphi \ge 0$ be the net maternity function, measurable on $[0, \infty)$ and not almost everywhere zero, and assume $f(s) = \int_0^\infty e^{-sa}\varphi(a)\, da$ is finite for every real $s$ (for example, $\varphi$ vanishes outside a reproductive interval $[\alpha, \beta]$). Then $f$ is continuous and strictly decreasing on $\mathbb{R}$, with $f(s) \to \infty$ as $s \to -\infty$ and $f(s) \to 0$ as $s \to \infty$, so the characteristic equation $f(r) = 1$ has exactly one real root $r$ (Feller 1941; Inaba 2017, Chapter 1). Since $f(0) = R_0 = \int_0^\infty \varphi$, the net reproduction ratio, $r > 0$, $r = 0$ or $r < 0$ according as $R_0 > 1$, $R_0 = 1$ or $R_0 < 1$. Writing $\varphi = R_0 g$ with $g$ a probability density, the characteristic equation is $R_0 \int e^{-ra} g(a)\, da = 1$, which is the [Euler–Lotka equation for the reproductive number](../../../../epidemiology/reproduction-numbers/euler-lotka-equation-and-the-reproduction-number/renewal-exp-iff-reproduction-number.md) with $R = R_0$ and generation-interval law $g$; the statements above give the existence, uniqueness and sign of its real root, and the next sentence its dominance. Every complex root $z = u + iv$ with $v \ne 0$ satisfies $u < r$ (Feller 1941; Inaba 2017, Chapter 1): from $1 = \int e^{-ua}\cos(va)\varphi(a)\, da < \int e^{-ua}\varphi(a)\, da = f(u)$, where the inequality is strict because $\cos(va) < 1$ off the lattice $(2\pi/|v|)\mathbb{Z}$, which has measure zero, and $f$ is strictly decreasing.

## Depends on

- [Euler–Lotka equation for the reproductive number](../../../../epidemiology/reproduction-numbers/euler-lotka-equation-and-the-reproduction-number/renewal-exp-iff-reproduction-number.md)
- [Exponential integrability of net maternity](net-maternity-exponential-moments.md)
- [Real Lotka transform](../../matrix-population-models/char-fun.md)
- [Complex Lotka transform](../../matrix-population-models/char-fun-complex.md)

## Proof depends on

- [Shape of the Lotka transform without an age cutoff](lotka-transform-on-the-real-line.md)
- [The real Lotka root and the replacement threshold](lotka-real-root-and-replacement.md)
- [Strict dominance of the real Lotka root for a density](lotka-dominance-for-densities.md)

## Related topics

- [Periodic fertility and tied Lotka roots in discrete time](periodic-fertility-and-lotka-roots.md)

## Sources

- ATLAS, `library/Domains/Biology/Ecology/LotkaCharacteristicRoot.lean`, `charFun`, `existsUnique_charFun_eq_one` and `sign_of_charFun_eq_one`, and `library/Domains/Biology/Ecology/LotkaCharacteristicEquation.lean`, `charFunComplex` and `re_lt_of_charFunComplex_eq_one`. These root theorems cover the special case of a bounded reproductive span.
- Original result: A. J. Lotka, Relation between birth rates and death rates, Science 26 (1907), 21–22 (not read; unverified). <https://doi.org/10.1126/science.26.653.21.b>
- W. Feller, On the integral equation of renewal theory, Ann. Math. Statist. 12 (1941), 243–267 (not read; unverified).
- H. Inaba, *Age-Structured Population Dynamics in Demography and Epidemiology*, Springer, 2017, Chapter 1 (not read; unverified). <https://doi.org/10.1007/978-981-10-0188-8>
