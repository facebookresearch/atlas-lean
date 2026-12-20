# Uniform exponential decay under an eventually bounded coefficient perturbation

Let $A,B:[0,\infty)\to\mathbb R^{n\times n}$ be continuous. Write $\Pi_H(t,s)$ for the matrix taking the state at time $s$ to the state at time $t$ in $\dot x=H(t)x$, and use the operator norm induced by the Euclidean vector norm. Suppose there are $t_0\ge0$, $C,\alpha>0$ and $b_0\ge0$ such that

$$\|\Pi_A(t,s)\|\le C e^{-\alpha(t-s)}\quad(t\ge s\ge t_0),\qquad \|B(t)\|\le b_0\quad(t\ge t_0).$$

If $Cb_0<\alpha$, then, for some constant $D>0$ independent of both times,

$$\|\Pi_{A+B}(t,s)\|\le D e^{-(\alpha-Cb_0)(t-s)}\qquad(t\ge s\ge0).$$

The hypothesis controls every starting time on the tail, not just solutions starting at zero. The perturbed estimate covers the initial interval too, but does not require its prefactor to be one.

## Depends on

- [Continuous map between topological spaces](../../../../Topology/topological-spaces/continuous-map.md)
- [Linear Solution Operator](../../dependence-on-initial-data/linear-solution-operator.md)
- [Bounded linear operator between normed spaces, and its operator norm](../../../operator-theory/bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md)

## Proof depends on

- [Variation of constants for time-varying linear systems](../../linear-systems-and-fundamental-matrices/variation-of-parameters-time-varying.md): for $s\ge t_0$ view $B(r)x(r)$ as forcing in the unperturbed equation. After taking norms, set $y(t)=e^{\alpha(t-s)}\|x(t)\|$ to cancel the unperturbed exponential factor under the integral.
- [Norm of an integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/norm-integral-le-integral-norm.md): apply the norm bound with Lebesgue measure restricted to the time interval to pass from the vector integral to the scalar inequality for the solution norm.
- [Gronwall inequality in integral form](../../existence-and-uniqueness-of-solutions/gronwall-inequality/gronwall-inequality-integral-form.md): the result is $y(t)\le C\|x(s)\|+Cb_0\int_s^t y(r)\,dr$. Translate the initial time to zero and apply the constant-coefficient integral estimate. Undoing the weight gives the rate $\alpha-Cb_0$.
- [Fundamental matrix of a linear system](../../linear-systems-and-fundamental-matrices/fundamental-matrix-linear-system.md): on the compact initial triangle $0\le s\le t\le t_0$, $\Pi_{A+B}(t,s)=X(t)X(s)^{-1}$ for a continuous invertible fundamental matrix. The weighted norm of this product has a finite supremum there.
- [The operator norm is submultiplicative](../../../operator-theory/bounded-operators/operator-norms-open-mapping-uniform-boundedness/operator-norm-submultiplicative.md): when $s<t_0<t$, split $\Pi_{A+B}(t,s)$ at $t_0$ by the evolution composition law and multiply the early and tail estimates. Enlarge the constant once for all three time regimes.

## Related topics

- [Spectral separation bound for a normal linear ODE](../norm-sub-le-exp-of-is-star-normal.md): the base estimate gives a spectral rate for a constant normal matrix; here neither coefficient need be constant or normal, and the prefactor allows transient amplification.

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=108), author-hosted preliminary version, AMS Graduate Studies in Mathematics 140, §3.7, Theorem 3.20, (3.149)–(3.152), pp. 97–98; §3.4, (3.83), (3.87)–(3.88), and (3.97) for principal solutions, composition and variation of constants. For the norm of an interval integral see pinned Mathlib [integral norm inequality](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/IntervalIntegral/Basic.lean#L754 "intervalIntegral.norm_integral_le_integral_norm").
