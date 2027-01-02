# A local basin for the partially locked Kuramoto branch

Let $g$ be an even, bounded, continuous probability density on $\mathbb R$, strictly decreasing on $[0,\infty)$, and $K>2/(\pi g(0))$. Take the principal partially locked state $f_s$ with real order parameter $r_s>0$. For $a>0$ put

$$
\|u\|_a^2=\int_{\mathbb R}e^{2a\tau}\big(|u(\tau)|^2+|u'(\tau)|^2\big)\,d\tau,
\qquad \|U\|_{a,0}^2=\sum_{\ell=1}^{\infty}\|U_\ell\|_a^2,
$$

using the weak derivative and a one-sided exponential weight. For a finite measure $f$ on the cylinder $\mathbb T\times\mathbb R$, let $\widehat f$ denote the sequence of transforms with indices $\ell\ge1$:

$$
\widehat f_\ell(\tau)=\int_{\mathbb T\times\mathbb R}e^{-i(\ell\theta+\tau\omega)}\,f(d\theta,d\omega),\qquad
\widehat g(\tau)=\int_{\mathbb R}e^{-i\tau\omega}g(\omega)\,d\omega.
$$

Fix $a>0$ with $\|\widehat g\|_a<\infty$. There are $\epsilon,b>0$ such that for any initial probability measure $f_{\rm in}$ with marginal $g(\omega)\,d\omega$ in the basin

$$
\|\widehat{f_{\rm in}}-\widehat{f_s}\|_{a,0}<\epsilon,
$$

the continuum solution tends weakly to $R_{\Theta_\infty} f_s$ for some $\Theta_\infty\in\mathbb T$, where $R_\Theta$ subtracts $\Theta$ from the phase. In particular

$$
|\eta(t)-e^{-i\Theta_\infty}r_s|=O(e^{-bt}),\qquad r(t)\longrightarrow r_s.
$$

This neighborhood excludes the stationary incoherent state. Smallness here is relative to $f_s$ at the given coupling, not a bound on the phase coefficients of a frequency-independent law. The limiting phase can depend on the initial measure.

## Depends on

- [Continuum Kuramoto flow and order parameter](continuum-kuramoto-flow.md)
- [Principal partially locked measure and its rotations](kuramoto-locked-measure.md)
- [Incoherence](kuramoto-incoherence.md)

## Proof depends on

- [Supercritical fixed point of the self-consistency map](../../../Dynamics/smooth-dynamics/synchronization-and-collective-motion/mean-field-kuramoto-critical-coupling.md)

## Sources

- H. Dietert, B. Fernandez and D. Gérard-Varet, [Landau damping to partially locked states in the Kuramoto model](https://arxiv.org/abs/1606.04470v1), *Communications on Pure and Applied Mathematics* 71 (2018), §§1.2 and 2, (3), Theorem 2.1 and the discussion following it, Corollary 2.2 with the same initial measure, and §6.1 (verification of (6) for symmetric unimodal densities).
