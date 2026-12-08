# Extinction threshold of the death rate

For a cycle-length law $\mu$, the number
$m_* = \inf\{m \ge 0 : 2\,\mathcal L\mu(m) \le 1\}$. When $\mu$ is a probability law with
$\mu((-\infty, 0]) = 0$, it is the unique $m_* \ge 0$ with $2\,\mathcal L\mu(m_*) = 1$, and it is
positive (`meanOffspring_extinctionThreshold`, `extinctionThreshold_eq_iff`,
`extinctionThreshold_pos`). For other measures the infimum follows Lean's conventions
(`sInf ∅ = 0`).

## Sources

- Y. Kozitsky and K. Pilorz, arXiv:2003.09342 (2020), Section 3.1, Eq. (3.4), <https://arxiv.org/abs/2003.09342>.
