# Laplace transform of a scalar multiple

Let $E$ be a complex normed space, let $f:\mathbb R\to E$ and let $s,c\in\mathbb C$. Assume that $t\mapsto e^{-st}f(t)$ is integrable on $(0,\infty)$. Then the one-sided Laplace transform of $cf$ converges at $s$ and

$$
\mathcal L(cf)(s)=c\,\mathcal L f(s).
$$

Here $\mathcal L h(s)$ denotes the Bochner integral of $e^{-st}h(t)$ over $(0,\infty)$ with respect to Lebesgue measure. If $E$ is incomplete, the integral is defined to be zero. Convergence still requires integrability.

## Sources

- ATLAS, [hasLaplace_const_smul](https://github.com/facebookresearch/atlas-lean/blob/ea4b1150aaaedd15dad8883453309f33df9bb057/library/MathlibExt/Analysis/LaplaceTransform/BasicProperties.lean#L97-L103), for the stated result.
- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), 6th ed., version 6.12 (11 December 2026), §6.1.1, Theorem 6.1.1, p. 295, for the real scalar case.
