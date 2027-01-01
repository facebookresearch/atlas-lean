# Cramér distance

The Cramér distance between two laws on the real line is the $L^2$ distance between their cumulative distribution functions.

For Borel probability measures $\nu_1, \nu_2$ on $\mathbb{R}$ let $F_{\nu_i}(t) = \nu_i((-\infty, t])$ be their cumulative distribution functions (Mathlib's `ProbabilityTheory.cdf`). The Cramér distance is the $L^2$ norm of $F_{\nu_1} - F_{\nu_2}$ for Lebesgue measure,

$$\ell_2(\nu_1, \nu_2) = \Bigl( \int_{\mathbb{R}} \bigl(F_{\nu_1}(t) - F_{\nu_2}(t)\bigr)^2 \, dt \Bigr)^{1/2} \in [0, \infty],$$

where the integral is that of a nonnegative function, taken in $[0, \infty]$, so the distance is $\infty$ when the integral is.

## Remarks

Rowland et al., §4.1, Definition 3 also take the supremum of the component distances over state–action pairs.

## Sources

- M. Rowland, M. G. Bellemare, W. Dabney, R. Munos and Y. W. Teh, *An Analysis of Categorical Distributional Reinforcement Learning*, Proceedings of the 21st International Conference on Artificial Intelligence and Statistics (AISTATS 2018); numbers from arXiv:1802.08163v1, <https://arxiv.org/abs/1802.08163v1>: Section 4.1, Definition 3.
