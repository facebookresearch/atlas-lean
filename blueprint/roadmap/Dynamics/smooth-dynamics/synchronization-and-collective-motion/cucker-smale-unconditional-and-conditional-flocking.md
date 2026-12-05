# Unconditional and conditional Cucker–Smale flocking

In the Cucker–Smale system with positive nonincreasing weight $\psi$ and $\lambda > 0$, if $V(0) < \lambda \int_{X(0)}^\infty \psi(\sqrt{2} s)\, ds$, then $X(t)$ stays uniformly bounded and $V(t)$ decays exponentially to $0$. For $\psi(r) = (1 + r^2)^{-\beta/2}$, flocking is unconditional whenever $0 \le \beta \le 1$.

## Statement

Let $(x(t), v(t))$ solve the $N$-agent Cucker–Smale system ($N \ge 2$, $\lambda > 0$) with bounded continuous nonincreasing weight $\psi : [0, \infty) \to (0, \infty)$ and $L^2$ fluctuation norms $(X(t), V(t))$. Suppose the initial configuration satisfies

$$
V(0) < \lambda \int_{X(0)}^\infty \psi(\sqrt{2}\, s)\, ds.
$$

Then:

1. (**Uniform spatial bound.**) There exists a unique real number $X_\infty \ge X(0)$ solving $V(0) = \lambda \int_{X(0)}^{X_\infty} \psi(\sqrt{2}\, s)\, ds$, and $X(t) \le X_\infty$ for all $t \ge 0$.
2. (**Exponential velocity alignment.**) For all $t \ge 0$,

    $$
    V(t) \le V(0)\, \exp\bigl(-\lambda\, \psi(\sqrt{2}\, X_\infty)\, t\bigr),
    $$

    so $\lim_{t \to \infty} V(t) = 0$ and the system exhibits asymptotic flocking.

3. (**Sharp exponent dichotomy for $\psi(r) = (1 + r^2)^{-\beta/2}$.**)
   - If $0 \le \beta \le 1$, then $\int_0^\infty \psi(\sqrt{2}\, s)\, ds = \infty$, so the hypothesis holds for **every** initial datum $(x(0), v(0))$ (**unconditional flocking**; Cucker–Smale proved $0 \le \beta < 1$ in this normalization, and Ha–Tadmor and Ha–Liu added the endpoint $\beta = 1$).
   - If $\beta > 1$, then $\int_0^\infty \psi(\sqrt{2}\, s)\, ds < \infty$, so flocking holds whenever $V(0)$ is below the finite threshold $\lambda \int_{X(0)}^\infty (1 + 2s^2)^{-\beta/2}\, ds$ (**conditional flocking**).

## Proof idea

Because $\psi$ is strictly positive and continuous, $F(R) = \lambda \int_{X(0)}^R \psi(\sqrt{2}\, s)\, ds$ is continuous and strictly increasing on $[X(0), \infty)$ with $F(X(0)) = 0$ and $\lim_{R \to \infty} F(R) > V(0)$, giving a unique $X_\infty \ge X(0)$ with $F(X_\infty) = V(0)$. By the Ha–Tadmor Lyapunov inequality, for all $t \ge 0$ we have $F(X(t)) \le V(t) + F(X(t)) \le V(0) = F(X_\infty)$, which forces $X(t) \le X_\infty$. Since $\psi$ is nonincreasing, $\psi(\sqrt{2} X(t)) \ge \psi(\sqrt{2} X_\infty) > 0$ for all $t \ge 0$, so $\frac{d}{dt} V(t)^2 \le -2\lambda \psi(\sqrt{2} X_\infty) V(t)^2$; Grönwall's inequality immediately gives $V(t) \le V(0) e^{-\lambda \psi(\sqrt{2} X_\infty) t}$.

## Depends on

- [Cucker–Smale flocking model](cucker-smale-flocking-model.md)
- [Ha–Tadmor dissipative flocking inequality](ha-tadmor-dissipative-flocking-inequality.md)

## Proof depends on

- [Ha–Tadmor dissipative flocking inequality](ha-tadmor-dissipative-flocking-inequality.md)
- [One-sided decay estimate for a linear differential inequality](../../../Analysis/ordinary-differential-equations/gronwall-inequality/differential-inequalities-and-comparison/le-of-decay.md)

## Sources

- F. Cucker and S. Smale, ["Emergent behavior in flocks"](https://doi.org/10.1109/TAC.2007.895842), *IEEE Transactions on Automatic Control* 52 (2007), no. 5, 852–862, Theorem 1.
- S.-Y. Ha and J.-G. Liu, ["A simple proof of the Cucker–Smale flocking dynamics and mean-field limit"](https://doi.org/10.4310/CMS.2009.v7.n2.a2), *Communications in Mathematical Sciences* 7 (2009), no. 2, 297–325, Theorem 2.2.
- S.-Y. Ha and E. Tadmor, ["From particle to kinetic and hydrodynamic descriptions of flocking"](https://doi.org/10.3934/krm.2008.1.415), *Kinetic and Related Models* 1 (2008), no. 3, 415–435, Theorem 3.1.
