# Backward lifetime of interval heat data and attainment at the critical time

Let $L,\kappa>0$, set $c=\kappa\pi^2/L^2$, and let $e_n(x)=\sqrt{2/L}\sin(n\pi x/L)$, $n\ge1$, be the rescaled sine Hilbert basis of the real space $L^2(0,L;\mathbb R)$ for Lebesgue measure. The coefficients of $g\in L^2(0,L;\mathbb R)$ are $g_n=\int_0^Lg\,e_n\,dx$. Let $(S_t)_{t\ge0}$ be the forward heat semigroup for $u_t=\kappa u_{xx}$ on $(0,L)$ with homogeneous Dirichlet ends: the strongly continuous contraction semigroup on $L^2(0,L;\mathbb R)$ given by $S_tg=\sum_{n\ge1}e^{-cn^2t}g_ne_n$. Take a present profile $f\in L^2(0,L;\mathbb R)$ with coefficients $f_n$. Call $s\ge0$ admissible if $S_sg=f$ for some earlier profile $g\in L^2(0,L;\mathbb R)$. Interpret $-\log0=+\infty$. Then the lifetime $T_f$ of $f$ satisfies

$$
 \sup\{s:s\text{ is admissible}\}=T_f:=\liminf_{n\to\infty}\frac{-\log|f_n|}{cn^2}.
$$

Every $0\le s<T_f$ and no $s>T_f$ is admissible. At finite $T_f$, the endpoint $s=T_f$ is admissible exactly when $\sum_n e^{2cn^2T_f}|f_n|^2<\infty$; its earlier profile is then called the endpoint profile. Each admissible earlier profile is unique, with coefficients $e^{cn^2s}f_n$. For $0<T_f<\infty$, as $s\uparrow T_f$ these profiles converge in norm to the endpoint profile if it exists; otherwise their norms tend to infinity. An infinite lifetime $T_f=\infty$ means that every $s\ge0$ is admissible, not that a profile exists at an infinite look-back time.

Forward evolution shifts the lifetime exactly: $T_{S_tf}=T_f+t$ for every $t\ge0$, with infinity unchanged, and for finite $T_f$, if the endpoint $T_f$ is admissible for $f$, then the endpoint $T_f+t$ is admissible for $S_tf$. For any prescribed $T>0$, the profiles with coefficients $f_n=e^{-cn^2T}/n$ and $f_n=e^{-cn^2T}$ both have lifetime $T$; the endpoint $s=T$ is admissible for the first and not for the second.

## Depends on

- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [The sine Hilbert basis of $L^2([0, 1])$](../../../ordinary-differential-equations/boundary-value-problems-and-sturm-theory/green-s-operator-of-the-dirichlet-laplacian-on-0/sine-hilbert-basis.md)
- [Strongly continuous contraction semigroups, generators and cores](../../../operator-theory/strongly-continuous-contraction-semigroups.md)

## Proof depends on

- [Picard criterion](../../../operator-theory/compact-and-fredholm/ill-posed-problems-and-regularization/regularization-of-ill-posed-linear-equations/picard-criterion.md)
- [Single-mode solution of the Dirichlet heat equation](../heat-equation/single-mode-solution-of-the-dirichlet-heat-equation.md)

## Related topics

- [Instability of sine modes for the backward heat equation](../../../operator-theory/compact-and-fredholm/ill-posed-problems-and-regularization/ill-posed-equations-and-spectral-regularization/unstable-sine-modes-for-the-backward-heat-equation.md): shows loss of continuity by varying the data; the criterion here instead fixes one datum and determines existence at each earlier time.

## Expansion

A good expansion links:

- The rescaled sine Hilbert basis $\sqrt{2/L}\sin(n\pi x/L)$ of $L^2(0,L;\mathbb R)$, obtained from [the sine Hilbert basis of $L^2([0, 1])$](../../../ordinary-differential-equations/boundary-value-problems-and-sturm-theory/green-s-operator-of-the-dirichlet-laplacian-on-0/sine-hilbert-basis.md) by rescaling (no page yet; Ivrii, §6.1.1, printed pp. 209–210, uses these sine modes).
- Parseval's identity and the Riesz–Fischer theorem for a Hilbert basis of a real Hilbert space: coefficients determine the vector, and every square-summable sequence is a coefficient sequence (no page yet).
- The Dirichlet heat semigroup on $(0,L)$ as a diagonal operator in the sine coefficients, $(S_tg)_n=e^{-cn^2t}g_n$, and its strong continuity (no page yet), with [Strongly continuous contraction semigroups, generators and cores](../../../operator-theory/strongly-continuous-contraction-semigroups.md) and [Single-mode solution of the Dirichlet heat equation](../heat-equation/single-mode-solution-of-the-dirichlet-heat-equation.md).
- [Instability of sine modes for the backward heat equation](../../../operator-theory/compact-and-fredholm/ill-posed-problems-and-regularization/ill-posed-equations-and-spectral-regularization/unstable-sine-modes-for-the-backward-heat-equation.md), for the backward problem in the same coefficients.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=220), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §6.1.1, (6.1.5)–(6.1.9), printed pp. 209–210, for the setting, the heat equation on an interval with homogeneous Dirichlet ends and its sine modes, and for the sine coefficients of the initial profile.

- C. Clason, *Regularization of Inverse Problems*, arXiv:2001.00617v2, §3.2, Theorem 3.10, (3.13)–(3.14), p. 23. Applied to the Dirichlet heat operator in its sine basis, Picard’s criterion gives the weighted square-summability test at fixed time and the unique earlier profile. The lifetime formula, its threshold alternatives, the shift law and the two examples are derived here.
