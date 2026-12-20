# Trapezoidal and Hermite–Simpson direct collocation

Direct collocation transcribes a continuous-time optimal control problem $\dot x = f(x, u)$ into a finite-dimensional sparse nonlinear program over knot states $x_k$ and controls $u_k$ by enforcing polynomial defect constraints at knot intervals via trapezoidal or Hermite–Simpson quadrature rules.

Consider the continuous-time trajectory optimization problem on $[0, T]$ with smooth dynamics $\dot x = f(x, u)$, running cost $\ell(x, u)$, terminal cost $\Phi(x(T))$, boundary conditions $(x(0), x(T)) \in \mathcal{B}$, and path constraints $g(x(t), u(t)) \le 0$. Partition $[0, T]$ into $N$ intervals $0 = t_0 < t_1 < \dots < t_N = T$ with step sizes $h_k = t_{k+1} - t_k > 0$, knot variables $x_k \in \mathbb{R}^n$, $u_k \in \mathbb{R}^m$, shorthand $f_k = f(x_k, u_k)$, $\ell_k = \ell(x_k, u_k)$, and knot path constraints $g(x_k, u_k) \le 0$ ($k = 0, \dots, N$).

1. **Trapezoidal direct collocation.** Approximating $\dot x$ linearly (so $x$ is piecewise quadratic) on $[t_k, t_{k+1}]$ imposes the **$N$ defect constraints** and quadrature objective

    $$
    x_{k+1} - x_k - \frac{h_k}{2}(f_k + f_{k+1}) = 0, \qquad J_{\mathrm{trap}} = \Phi(x_N) + \sum_{k=0}^{N-1} \frac{h_k}{2}(\ell_k + \ell_{k+1}).
    $$

2. **Hermite–Simpson direct collocation.** Interpolating $x$ on $[t_k, t_{k+1}]$ by the unique cubic Hermite spline matching $(x_k, f_k)$ and $(x_{k+1}, f_{k+1})$ determines the **midpoint state**

    $$
    x_{k+1/2} = \frac{1}{2}(x_k + x_{k+1}) + \frac{h_k}{8}(f_k - f_{k+1}),
    $$

    and with midpoint control $u_{k+1/2}$, $f_{k+1/2} = f(x_{k+1/2}, u_{k+1/2})$, $\ell_{k+1/2} = \ell(x_{k+1/2}, u_{k+1/2})$, and midpoint path constraint $g(x_{k+1/2}, u_{k+1/2}) \le 0$, imposes the **Simpson defect constraint** and quadrature objective

    $$
    x_{k+1} - x_k - \frac{h_k}{6}\big(f_k + 4 f_{k+1/2} + f_{k+1}\big) = 0, \qquad J_{\mathrm{HS}} = \Phi(x_N) + \sum_{k=0}^{N-1} \frac{h_k}{6}(\ell_k + 4\ell_{k+1/2} + \ell_{k+1}).
    $$

Under standard smoothness assumptions, trapezoidal and Hermite–Simpson collocation correspond to implicit Runge–Kutta discretizations of global accuracy $O(h^2)$ and $O(h^4)$, respectively (Betts 2010).

## Depends on

- [Error of the composite Simpson rule](../../../../Analysis/numerical-analysis/quadrature-interpolation-and-differentiation/numerical-quadrature/composite-simpson-rule-error.md)
- [Composite trapezoidal rule](../../../../Analysis/numerical-analysis/quadrature-interpolation-and-differentiation/numerical-quadrature/trapezoidal-integral.md)

## Proof depends on

- [Error of the composite Simpson rule](../../../../Analysis/numerical-analysis/quadrature-interpolation-and-differentiation/numerical-quadrature/composite-simpson-rule-error.md)
- [Composite trapezoidal rule](../../../../Analysis/numerical-analysis/quadrature-interpolation-and-differentiation/numerical-quadrature/trapezoidal-integral.md)

## Sources

- J. T. Betts, *Practical Methods for Optimal Control and Estimation Using Nonlinear Programming*, 2nd ed., SIAM, 2010, [doi:10.1137/1.9780898718577](https://doi.org/10.1137/1.9780898718577), trapezoidal and Hermite–Simpson direct collocation transcription.
