# Gamma cycle lengths are almost surely positive

For all real $k$ and $r$, the Gamma law
with shape $k$ and rate $r$ (Mathlib's `gammaMeasure k r`, the measure with density
`gammaPDF k r`, which vanishes on $(-\infty, 0)$) gives mass $0$ to $(-\infty, 0]$. In particular
exponential cycle lengths (`expMeasure r = gammaMeasure 1 r`) are almost surely positive.

## Sources

- Y. Kozitsky and K. Pilorz, arXiv:2003.09342 (2020), Section 3.1, Eq. (3.5), <https://arxiv.org/abs/2003.09342>.
