# 1D extinction criterion for Wolbachia

This page concerns a bistable reaction–diffusion model for the frequency of *Wolbachia*-infected mosquitoes on the line. It asks which initial frequency profiles are small enough that the infection is sure to disappear from the whole population.

**Setting.** The infection frequency $p(t,x) \in [0,1]$, $x \in \mathbb R$, satisfies

$$ \partial_t p - \sigma\Delta p = f(p), $$

with $\sigma > 0$ and a bistable $f$: there is $\theta \in (0,1)$ with $f(0) = f(\theta) = f(1) = 0$, $f < 0$ on $(0,\theta)$, $f > 0$ on $(\theta, 1)$ and $\int_0^1 f > 0$. Let $F(x) = \int_0^x f$ and let $\theta_c \in (0,1)$ be the unique zero of $F$ in $(0,1)$. The ground state $v_{\theta_c}$ is the positive stationary solution, $-\sigma v'' = f(v)$, that decays to $0$ at infinity and is maximal at $x = 0$; in dimension one it is unique up to translation, symmetric and decreasing in $|x|$, with $v_{\theta_c}(0) = \theta_c$. Here $\zeta \in \mathbb R$ is a translation. The condition $p(0,\cdot) < \theta$ everywhere means that the initial datum stays below $\theta$ by a uniform margin, that is $\sup_{x \in \mathbb R} p(0,x) < \theta$. The conclusion $p \to 0$ uniformly means $\sup_{x \in \mathbb R} p(t,x) \to 0$ as $t \to \infty$.

**Proposition.** For a solution $p$ of the equation above, in dimension one, if $p(0,\cdot) < \theta$ everywhere or $p(0,\cdot) < v_{\theta_c}(\cdot - \zeta)$ for some $\zeta$ (the ground state), then $p \to 0$ uniformly.

## Expansion

The ground state $v_{\theta_c}$ separates extinction from invasion (sharp threshold results of Du–Matano and Muratov–Zhong).

## Sources

- Martin Strugarek, Nicolas Vauchelet, Jorge P. Zubelli, "Quantifying the survival uncertainty of Wolbachia-infected mosquitoes in a spatial model", arXiv:1608.06792 (2016), Section 2.1 (Proposition 1). <https://doi.org/10.48550/arXiv.1608.06792>. Published version: Mathematical Biosciences & Engineering 15(4) (2018), 961–991, <https://doi.org/10.3934/mbe.2018043>; locators above refer to the arXiv version.
