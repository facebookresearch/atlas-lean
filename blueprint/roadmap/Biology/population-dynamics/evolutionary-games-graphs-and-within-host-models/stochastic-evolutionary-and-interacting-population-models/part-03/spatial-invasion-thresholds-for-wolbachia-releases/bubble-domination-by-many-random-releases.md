# Bubble domination by many random releases

This page concerns releases of *Wolbachia*-infected mosquitoes at many randomly placed points in a region of any dimension. It asks how likely it is that the resulting infection-frequency profile lies above a bubble that guarantees invasion when the number of releases grows.

**Setting.** The infection frequency $p(t,x) \in [0,1]$, $x \in \mathbb R^d$, satisfies

$$ \partial_t p - \sigma\Delta p = f(p), $$

with $\sigma > 0$ and a bistable $f$: there is $\theta \in (0,1)$ with $f(0) = f(\theta) = f(1) = 0$, $f < 0$ on $(0,\theta)$, $f > 0$ on $(\theta, 1)$ and $\int_0^1 f > 0$. Let $F(x) = \int_0^x f$ and let $\theta_c \in (0,1)$ be the unique zero of $F$ in $(0,1)$. For $\alpha \in (\theta_c, 1]$ let

$$ R_\alpha = \sqrt\sigma\,\inf_{\rho\in\Gamma}\sqrt{\frac{1-\rho^d}{(1-\rho)^2}\cdot\frac{1}{\int_0^\alpha\big(1 - \frac{1-\rho}{\alpha}x\big)^d f(x)\,dx}}, \qquad \Gamma = \Big\{\rho \in (0,1) : \int_0^\alpha\big(1 - \tfrac{1-\rho}{\alpha}x\big)^d f(x)\,dx > 0\Big\}, $$

and let the *$\alpha$-bubble* $v_\alpha$ be the compactly supported, radially non-increasing function with $v_\alpha(0) = \alpha$, supported in the ball of radius $R_\alpha$, given by the bubble criterion, whose domination by the initial datum guarantees invasion. Suppose a resident population of uniform density $N_0$ receives released infected mosquitoes with density $X(x)$, so $p(0,x) = X(x)/(X(x) + N_0)$. For $k$ releases of sizes $N_1, \dots, N_k$ at points $x_1, \dots, x_k$, $X(x) = \sum_{i=1}^k N_i\,G_{\sigma,d}(x - x_i)$ with $G_{\sigma,d}(y) = (2\pi\sigma)^{-d/2}e^{-|y|^2/(2\sigma)}$. The release points are placed at random: independent and uniformly distributed in a compact set $\Omega \subset \mathbb R^d$. The profile dominates a bubble when $p(0,x) \ge v_{\alpha'}(|x - x_0|)$ for all $x$, for some $\alpha' \in (\theta_c, 1]$ and some $x_0 \in \mathbb R^d$.

**Proposition.** In any dimension, if $\alpha \in (\theta_c, 1)$ and each of $k$ releases has size at least $N^* = (2\pi\sigma)^{d/2}\frac{\alpha}{1-\alpha}N_0$, with release points placed at random in a compact set containing a ball of radius $R_\alpha$, the probability that the resulting profile dominates a bubble tends to $1$ as $k \to \infty$.

## Expansion

The multi-release result is a coupon-collector argument on the random release positions.

## Sources

- Martin Strugarek, Nicolas Vauchelet, Jorge P. Zubelli, "Quantifying the survival uncertainty of Wolbachia-infected mosquitoes in a spatial model", arXiv:1608.06792 (2016), Section 2.3 (Proposition 2). <https://doi.org/10.48550/arXiv.1608.06792>. Published version: Mathematical Biosciences & Engineering 15(4) (2018), 961–991, <https://doi.org/10.3934/mbe.2018043>; locators above refer to the arXiv version.
