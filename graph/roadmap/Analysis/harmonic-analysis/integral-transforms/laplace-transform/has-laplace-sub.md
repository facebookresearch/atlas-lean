# Laplace transform of a difference

Let $E$ be a complex normed space, let $f,g:\mathbb R\to E$ and let $s\in\mathbb C$. Assume that $t\mapsto e^{-st}f(t)$ and $t\mapsto e^{-st}g(t)$ are integrable on $(0,\infty)$. Then the one-sided Laplace transform of $f-g$ converges at $s$ and

$$
\mathcal L(f-g)(s)=\mathcal L f(s)-\mathcal L g(s).
$$

Here $\mathcal L h(s)$ denotes the Bochner integral of $e^{-st}h(t)$ over $(0,\infty)$ with respect to Lebesgue measure. If $E$ is incomplete, the integral is defined to be zero. Convergence still requires integrability.

## Sources

- ATLAS, [hasLaplace_sub](https://github.com/facebookresearch/atlas-lean/blob/ea4b1150aaaedd15dad8883453309f33df9bb057/library/MathlibExt/Analysis/LaplaceTransform/BasicProperties.lean#L88-L95), for the stated result.
- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), 6th ed., version 6.12 (11 December 2026), §6.1.1, Theorem 6.1.1, p. 295, for the real scalar case.
