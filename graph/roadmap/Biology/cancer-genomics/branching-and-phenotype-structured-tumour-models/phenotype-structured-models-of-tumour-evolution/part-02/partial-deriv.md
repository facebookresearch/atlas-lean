# Partial derivative in one trait

For a function $u$ of labelled configurations, the
classical derivative $\frac{\partial}{\partial x_i} u(\langle n, x\rangle)$ of
$s \mapsto u(\langle n, x_1, \dots, x_{i-1}, s, x_{i+1}, \dots, x_n\rangle)$ at $s = x_i$, which is
$0$ where that derivative does not exist (Lean's `deriv`).

## Sources

- Y. Kozitsky and K. Pilorz, arXiv:2003.09342 (2020), Section 3.2, formula (3.12), <https://arxiv.org/abs/2003.09342>.
