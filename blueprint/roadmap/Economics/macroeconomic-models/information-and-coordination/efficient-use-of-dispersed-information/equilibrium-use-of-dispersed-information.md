# Equilibrium use of dispersed information

In a [quadratic economy with dispersed information](quadratic-economy-with-dispersed-information.md), with
$\kappa(\theta) = \kappa_0 + \kappa_1\theta$ the complete-information equilibrium and $\alpha = U_{kK}/(-U_{kk})$:

1. A strategy $k : \mathbb{R}^2 \to \mathbb{R}$, linear or not, is an equilibrium if and only if for all $(x, y)$

    $$k(x, y) = \mathbb{E}\bigl[(1 - \alpha)\kappa(\theta) + \alpha K(\theta, y) \,\big|\, x, y\bigr],\qquad K(\theta, y) = \int k(x', y)\,dP(x'\mid\theta, y).$$

2. A linear equilibrium exists, is unique, and is given by

    $$k(x, y) = \kappa_0 + \kappa_1\bigl[(1 - \gamma)x + \gamma z\bigr],\qquad \gamma = \delta + \frac{\alpha\delta(1 - \delta)}{1 - \alpha(1 - \delta)} .$$

    Here $\gamma > \delta$ when $\alpha > 0$ and $\gamma < \delta$ when $\alpha < 0$: strategic complementarity tilts the
equilibrium toward public information, substitutability toward private information.

## Depends on

- [Quadratic economy with dispersed information](quadratic-economy-with-dispersed-information.md)

## Proof depends on

None.

## Sources

- G.-M. Angeletos and A. Pavan, "Efficient use of information and social value of information", *Econometrica* 75(4):1103–1142, 2007, <https://doi.org/10.1111/j.1468-0262.2007.00783.x>, Proposition 1, equations (5)–(8), and the discussion following it; Appendix, proof of Proposition 1.
