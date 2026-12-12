# Martingale criterion for stochastic exponentials of diffusions

For the [stochastic exponential driven by a one-dimensional diffusion](stochastic-exponential-driven-by-a-one-dimensional-diffusion.md), $Z$ is a martingale if and only if at least one of (a), (b) and at least one of (c), (d) hold:

- (a) $\tilde Y$ does not exit $J$ at $r$; (b) $r$ is good;
- (c) $\tilde Y$ does not exit $J$ at $l$; (d) $l$ is good.

The same condition characterizes the martingale property of $Z$ on $[0, T]$ for each fixed $T \in (0, \infty)$.

## Depends on

- [Stochastic exponential driven by a one-dimensional diffusion](stochastic-exponential-driven-by-a-one-dimensional-diffusion.md)

## Proof route

$Z$ is a martingale on $[0, T]$ exactly when the law $\tilde P$ of $\tilde Y$ is absolutely continuous with respect to the law $P$ of $Y$ on paths up to time $T$, which in turn is equivalent to the separating time $S$ of $P$ and $\tilde P$ exceeding $T$ $\tilde P$-almost surely. All interior points of $J$ are non-separating here, and an endpoint is non-separating exactly when it is good, so $S > T$ $\tilde P$-almost surely precisely when $\tilde Y$ does not exit $J$ at a bad endpoint. The case $b = 0$ almost everywhere is checked directly.

## Sources

- A. Mijatović and M. Urusov, "On the martingale property of certain local martingales", *Probability Theory and Related Fields* 152(1–2):1–30, 2012, <https://doi.org/10.1007/s00440-010-0314-7>, read from arXiv:0905.3701v3, whose arXiv comment states that it is to appear in the journal: Section 2, Theorem 2.1 and the remark after it; Section 5, Lemma 5.4 and Theorem 5.5 with its remarks; Section 6, Lemma 6.4 and the proof of Theorem 2.1.
