# Single Gaussian release size threshold in 1D

This page concerns a single release of *Wolbachia*-infected mosquitoes into a uniform resident population on the line. It asks how many mosquitoes one release must contain so that the resulting infection-frequency profile lies above a bubble that guarantees invasion.

**Setting.** The infection frequency $p(t,x) \in [0,1]$, $x \in \mathbb R$, satisfies

$$ \partial_t p - \sigma\Delta p = f(p), $$

with $\sigma > 0$ and a bistable $f$: there is $\theta \in (0,1)$ with $f(0) = f(\theta) = f(1) = 0$, $f < 0$ on $(0,\theta)$, $f > 0$ on $(\theta, 1)$ and $\int_0^1 f > 0$. Let $F(x) = \int_0^x f$ and let $\theta_c \in (0,1)$ be the unique zero of $F$ in $(0,1)$. For $\alpha \in (\theta_c, 1)$, let $u_\alpha$ solve $\sigma u'' + f(u) = 0$ with $u(0) = \alpha$, $u'(0) = 0$; it decreases on $[0,\infty)$ and vanishes at $L_\alpha = \sqrt{\frac\sigma2}\int_0^\alpha\frac{dv}{\sqrt{F(\alpha) - F(v)}}$, which is finite. The *$\alpha$-bubble* is $v_\alpha(x) = \max\{0, u_\alpha(|x|)\}$, supported on $[-L_\alpha, L_\alpha]$. Suppose a resident population of uniform density $N_0$ receives released infected mosquitoes with density $X(x)$, so $p(0,x) = X(x)/(X(x) + N_0)$. The profile lies above some $\alpha$-bubble when there is $\alpha \in (\theta_c, 1)$ with $p(0,x) \ge v_\alpha(x)$ for all $x$.

**Lemma.** In dimension one, for a single release of $N$ mosquitoes with Gaussian profile $N(2\pi\sigma)^{-1/2}e^{-x^2/(2\sigma)}$ there is a constant $C > 0$ (depending only on $f$) such that the profile lies above some $\alpha$-bubble iff

$$ N \ge C\, N_0\sqrt{2\pi\sigma}. $$

## Expansion

For a Gaussian release, domination of a bubble is equivalent to a pointwise inequality between $\log\big(N/(N_0\sqrt{2\pi\sigma})\big)$ and an explicit function of the frequency level, whose worst case gives the constant $C$.

## Sources

- Martin Strugarek, Nicolas Vauchelet, Jorge P. Zubelli, "Quantifying the survival uncertainty of Wolbachia-infected mosquitoes in a spatial model", arXiv:1608.06792 (2016), Section 4.1 (Lemma 2, the lemma with the inequality $N \ge C N_0\sqrt{2\pi\sigma}$, in the proof of Proposition 5). <https://doi.org/10.48550/arXiv.1608.06792>. Published version: Mathematical Biosciences & Engineering 15(4) (2018), 961–991, <https://doi.org/10.3934/mbe.2018043>; locators above refer to the arXiv version.
