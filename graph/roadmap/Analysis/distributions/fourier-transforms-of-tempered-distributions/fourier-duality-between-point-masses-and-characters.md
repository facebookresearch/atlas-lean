# Angular Fourier duality between point masses and characters

Let $a\in\mathbb R^n$ and let $\delta_a$ evaluate a Schwartz test at $a$. Set $e_a(\xi)=\exp(-ia\cdot\xi)$, interpreted as the distribution $T_{e_a}$ given by $\langle T_{e_a},\varphi\rangle=\int e_a(\xi)\varphi(\xi)\,d\lambda(\xi)$, where $d\lambda=(2\pi)^{-n/2}\,dm$ for Lebesgue measure $m$. In the angular-frequency convention,

$$
 \mathcal F\delta_a=T_{e_a},\qquad \mathcal F^{-1}T_{e_a}=\delta_a.
$$

## Depends on

- [Angular Fourier transforms on tempered distributions](angular-fourier-transforms-on-tempered-distributions.md)
- [Real $n$-space with the Euclidean norm](../../function-spaces/radial-sobolev-embedding/rn.md)
- [Euclidean Volume](../../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md)
- [Bochner integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [Fourier integral at an inverse continuous character](../../harmonic-analysis/continuous-character-fourier-integrals/fourier-integral.md)

## Proof depends on

- [Fourier inversion formula](../../harmonic-analysis/fourier-transform/fourier-inv-fourier-eq.md): Fourier inversion on Schwartz tests, with the frequency rescaled to the angular convention.

## Sources

- Bruce K. Driver, [*Analysis Tools with Applications*, Part I](https://mathweb.ucsd.edu/~bdriver/231-02-03/Lecture_Notes/PDE-Anal-Book/analpde1.pdf#page=757), UC San Diego lecture notes, June 9, 2003, §34.5, Example 34.51, pp. 746–747, and Definition 34.45, p. 743; Notation 32.1, p. 683.
