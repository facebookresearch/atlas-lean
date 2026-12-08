# Input-to-state stability and ISS-Lyapunov characterization

A nonlinear system $\dot x = f(x, d)$ ($f(0, 0) = 0$) is input-to-state stable (ISS) if and only if it admits a smooth proper ISS-Lyapunov function whose derivative decays whenever $\|x\|_2$ exceeds a class-$\mathcal{K}$ gain of $\|d\|_2$, unifying asymptotic stability and bounded-input bounded-state robustness.

Let $f : \mathbb{R}^n \times \mathbb{R}^m \to \mathbb{R}^n$ be continuously differentiable with $f(0, 0) = 0$, and consider $\dot x = f(x, d)$ driven by measurable essentially bounded disturbance inputs $d \in L^\infty([0, \infty), \mathbb{R}^m)$. Recall that $\alpha : [0, \infty) \to [0, \infty)$ is class $\mathcal{K}$ if it is continuous, strictly increasing, with $\alpha(0) = 0$; class $\mathcal{K}_\infty$ if also $\alpha(r) \to \infty$ as $r \to \infty$; and $\beta : [0, \infty)^2 \to [0, \infty)$ is class $\mathcal{KL}$ if $\beta(\cdot, t) \in \mathcal{K}$ for fixed $t$ and $\beta(r, t) \downarrow 0$ as $t \to \infty$ for fixed $r$.

1. **Input-to-State Stability (ISS).** The system is **ISS** if there exist $\beta \in \mathcal{KL}$ and $\gamma \in \mathcal{K}$ such that for every $x_0 \in \mathbb{R}^n$ and every $d \in L^\infty([0, \infty), \mathbb{R}^m)$, the solution exists for all $t \ge 0$ and satisfies

    $$
    \|x(t)\|_2 \le \beta(\|x_0\|_2, t) + \gamma(\|d\|_\infty) \qquad \text{for all } t \ge 0.
    $$

2. **ISS-Lyapunov function.** A smooth function $V : \mathbb{R}^n \to [0, \infty)$ is an **ISS-Lyapunov function** if there exist $\alpha_1, \alpha_2, \alpha_3 \in \mathcal{K}_\infty$ and $\chi \in \mathcal{K}$ such that $\alpha_1(\|x\|_2) \le V(x) \le \alpha_2(\|x\|_2)$ for all $x \in \mathbb{R}^n$, and

    $$
    \|x\|_2 \ge \chi(\|d\|_2) \implies \nabla V(x)^\top f(x, d) \le -\alpha_3(\|x\|_2)
    $$

    (equivalently, $\nabla V^\top f(x, d) \le -\tilde\alpha_3(\|x\|_2) + \sigma(\|d\|_2)$ for some $\tilde\alpha_3 \in \mathcal{K}_\infty$, $\sigma \in \mathcal{K}$).

**Theorem (Sontag–Wang, 1995).** The system $\dot x = f(x, d)$ is input-to-state stable if and only if it admits a smooth ISS-Lyapunov function.

**Proof.** For sufficiency, on the exterior set $\{x : V(x) > \alpha_2(\chi(\|d\|_\infty))\}$ we have $\|x\|_2 \ge \chi(\|d\|_\infty) \ge \chi(\|d(t)\|_2)$ a.e., so $\dot V \le -\alpha_3(\alpha_2^{-1}(V)) < 0$; hence trajectories cannot escape every compact set, exist globally, enter the invariant sublevel set $\{V \le \alpha_2(\chi(\|d\|_\infty))\}$ at a uniform $\mathcal{KL}$ comparison rate, and remain inside $\|x\|_2 \le \alpha_1^{-1}(\alpha_2(\chi(\|d\|_\infty)))$ thereafter. Necessity follows from the converse Lyapunov theorem for robust stability of the auxiliary differential inclusion $\dot x \in \{f(x, d) : \|d\|_2 \le \rho(\|x\|_2)\}$ with sufficiently small gain margin $\rho \in \mathcal{K}_\infty$, established in Sontag and Wang (1995).

## Expansion

Statement prerequisites:

- [Solutions of locally Lipschitz ODEs that leave every compact set](../../../Analysis/ordinary-differential-equations/maximal-solutions-and-global-existence/ode-maximal-solution-exit-compact.md)

Proof prerequisites:

- [Solutions of locally Lipschitz ODEs that leave every compact set](../../../Analysis/ordinary-differential-equations/maximal-solutions-and-global-existence/ode-maximal-solution-exit-compact.md)

## Sources

- E. D. Sontag and Y. Wang, *On Characterizations of the Input-to-State Stability Property*, Systems & Control Letters 24(5) (1995), 351–359, [doi:10.1016/0167-6911(94)00050-6](https://doi.org/10.1016/0167-6911(94)00050-6), characterization of input-to-state stability via smooth ISS-Lyapunov functions.
