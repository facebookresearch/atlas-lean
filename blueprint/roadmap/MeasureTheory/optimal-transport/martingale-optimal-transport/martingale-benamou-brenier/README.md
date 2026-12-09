# Martingale Benamou–Brenier problem

This card is about a martingale analogue of the Benamou–Brenier formulation of optimal transport: among continuous martingales from $\mu$ to $\nu$ driven by Brownian motion, maximize the expected integrated trace of the volatility. Its unique optimizer, stretched Brownian motion, follows a Brownian particle as closely as the marginal constraints allow.

## Idea

The dynamic problem reduces to a static weak transport problem over martingale kernels, in which each kernel is coupled with the standard Gaussian; Brenier maps from the Gaussian to the kernels turn optimal kernels back into martingales. The optimizer interpolates between $\mu$ and $\nu$ consistently in time, as McCann's displacement interpolation does for classical transport.

## Statements

- [Static and dynamic martingale Benamou–Brenier problems](static-and-dynamic-martingale-benamou-brenier-problems.md)
- [The martingale Benamou–Brenier problem and stretched Brownian motion](martingale-benamou-brenier-problem.md)
- [Time consistency of the martingale displacement interpolation](martingale-displacement-interpolation-is-time-consistent.md)
- [Standard stretched Brownian motions are optimal](standard-stretched-brownian-motion-is-optimal.md)
- [Stretched Brownian motion is standard after conditioning on its start](stretched-brownian-motion-is-locally-standard.md)

## Sources

- J. Backhoff-Veraguas, M. Beiglböck, M. Huesmann and S. Källblad, "Martingale Benamou–Brenier: a probabilistic perspective", *The Annals of Probability* 48(5):2258–2289, 2020, <https://doi.org/10.1214/20-AOP1422>.
