# Martingale property of diffusion stochastic exponentials

This card is about deterministic tests for when the stochastic exponential of $\int b(Y)\,dW$, with $Y$ a one-dimensional diffusion, is a true martingale or a uniformly integrable martingale, rather than a strict local martingale.

## Idea

The stochastic exponential is a martingale exactly when the law of the auxiliary diffusion with drift shifted by $b\sigma$ is absolutely continuous with respect to the law of the original diffusion. Separating times reduce this to the behavior of the auxiliary diffusion at the endpoints: martingality fails exactly when it exits the state space at a bad endpoint, which is expressed through scale functions of the coefficients.

## Statements

- [Martingale criterion for stochastic exponentials of diffusions](martingale-criterion-for-diffusion-stochastic-exponentials.md)
- [Stochastic exponential driven by a one-dimensional diffusion](stochastic-exponential-driven-by-a-one-dimensional-diffusion.md)
- [Martingale criterion when the diffusion does not exit](martingale-criterion-when-the-diffusion-does-not-exit.md)
- [Uniform integrability criterion for stochastic exponentials of diffusions](uniform-integrability-criterion-for-diffusion-stochastic-exponentials.md)

## Sources

- A. Mijatović and M. Urusov, "On the martingale property of certain local martingales", *Probability Theory and Related Fields* 152(1–2):1–30, 2012, <https://doi.org/10.1007/s00440-010-0314-7>.
