# Martingale criterion when the diffusion does not exit

For the [stochastic exponential driven by a one-dimensional diffusion](stochastic-exponential-driven-by-a-one-dimensional-diffusion.md), if $Y$ does not exit $J$, then $Z$ is a martingale if and only if $\tilde Y$ does not exit $J$.

## Depends on

- [Stochastic exponential driven by a one-dimensional diffusion](stochastic-exponential-driven-by-a-one-dimensional-diffusion.md)

## Proof depends on

- [Martingale criterion for stochastic exponentials of diffusions](martingale-criterion-for-diffusion-stochastic-exponentials.md)

## Proof route

An endpoint at which exactly one of $Y$ and $\tilde Y$ exits is bad. Suppose $Y$ does not exit at $r$. If $\tilde Y$ does not exit at $r$, condition (a) holds; if $\tilde Y$ exits at $r$, then $r$ is bad and both (a) and (b) fail. So (a) or (b) holds exactly when $\tilde Y$ does not exit at $r$, and in the same way (c) or (d) holds exactly when $\tilde Y$ does not exit at $l$. The martingale criterion therefore reduces to $\tilde Y$ not exiting $J$.

## Sources

- A. Mijatović and M. Urusov, "On the martingale property of certain local martingales", *Probability Theory and Related Fields* 152(1–2):1–30, 2012, <https://doi.org/10.1007/s00440-010-0314-7>, read from arXiv:0905.3701v3, whose arXiv comment states that it is to appear in the journal: Section 2, Corollary 2.2 and the important remark before Theorem 2.1; Section 5, remark (iv) after Theorem 5.5.
