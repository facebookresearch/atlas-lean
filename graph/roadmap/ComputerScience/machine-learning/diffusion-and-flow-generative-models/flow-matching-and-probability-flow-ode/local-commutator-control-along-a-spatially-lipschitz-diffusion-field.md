# Local commutator control along a spatially Lipschitz diffusion field

Let $d\ge 1$ be an integer and $U=(0,1)\times\mathbb R^d$. Let $p$ and $g$ be real functions locally square integrable on $U$ for $dt\,dx$. Let $b:U\to\mathbb R^d$ be measurable and locally bounded. Suppose there is a constant $L\ge 0$ such that $|b(t,x)-b(t,y)|\le L|x-y|$ for all $t,x,y$. Assume

$$
D_b p:=\operatorname{div}_x(bp)-p\operatorname{div}_x b=g
$$

in distributions on $U$. Here $\operatorname{div}_x b$ is the sum of the weak spatial derivatives $\partial_{x_j}b_j$. This definition of $D_b p$ does not require a locally integrable full gradient of $p$.

Let $\rho$ be a nonnegative smooth function supported in the closed unit ball in $\mathbb R^d$ with integral one. For $\varepsilon>0$ set $\rho_\varepsilon(z)=\varepsilon^{-d}\rho(z/\varepsilon)$ and $p_\varepsilon=p*_x\rho_\varepsilon$, where convolution is in space only. As $\varepsilon\downarrow 0$,

$$
p_\varepsilon\longrightarrow p,\qquad b\cdot\nabla_x p_\varepsilon\longrightarrow g
\quad\text{in }L^2_{\mathrm{loc}}(U;dt\,dx).
$$

## Depends on

- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [The full derivative of a distribution](../../../../Analysis/distributions/distributional-derivatives/exists-fderiv-distribution.md): only spatial directions are used.
- [Mollification](../../../../Analysis/function-spaces/sobolev-spaces-and-variational-foundations/mollification.md)
- [Mollifier Rescaled](../../../../Analysis/function-spaces/sobolev-spaces-and-variational-foundations/mollifier-rescaled.md)

## Proof depends on

- [Weak-gradient bound for bounded Lipschitz functions](../../../../Analysis/harmonic-analysis/real-variable-methods/agreement-preserving-lipschitz-truncation/weak-gradient-bound-for-lipschitz-functions.md): applied to bounded truncations of the spatial components.
- [Fubini's theorem for iterated integrals](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md)
- [Smoothness and derivatives of a distribution convolved with a test function](../../../../Analysis/distributions/convolution-regularization/smoothness-and-derivatives-of-a-test-function-regularization.md)
- [Hölder's inequality for functions with values in $[0, \infty]$](../../../../MeasureTheory/lp-spaces/h-lder-and-minkowski-inequalities-for-integrals/h-lder-s-inequality/lintegral-mul-le-lp-mul-lq.md): the square-integrable case for the absolute values.
- [Smooth compactly supported functions are dense in $L^p$](../../../../MeasureTheory/lp-spaces/density-of-smooth-functions-in-l/dense-has-compact-support-cont-diff.md)

## Sources

The spatial approximation result is derived here using the linked definitions of mollification and distributional differentiation.
