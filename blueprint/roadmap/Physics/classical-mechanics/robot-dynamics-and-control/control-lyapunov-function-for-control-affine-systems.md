# Control Lyapunov function for control-affine systems

A Control Lyapunov Function (CLF) for a control-affine system $\dot x = f(x) + g(x) u$ ($f(0) = 0$) is a smooth positive-definite, radially unbounded function $V$ whose Lie derivative can be driven strictly negative at every nonzero state by some admissible control input $u$.

Let $D \subseteq \mathbb{R}^n$ be an open set containing the origin (taking $D = \mathbb{R}^n$ for global stabilization), and let $f : D \to \mathbb{R}^n$ and $g : D \to \mathbb{R}^{n \times m}$ be smooth with $f(0) = 0$, defining the control-affine system $\dot x = f(x) + g(x) u$ with $u \in \mathbb{R}^m$. For a $C^1$ function $V : D \to \mathbb{R}$, write the Lie derivatives $L_f V(x) = \nabla V(x)^\top f(x) \in \mathbb{R}$ and $L_g V(x) = \nabla V(x)^\top g(x) \in \mathbb{R}^{1 \times m}$.

1. **Control Lyapunov Function (CLF).** Taking $D = \mathbb{R}^n$, a smooth function $V : \mathbb{R}^n \to [0, \infty)$ is a **Control Lyapunov Function** for $\dot x = f(x) + g(x) u$ if:

    - $V$ is positive definite ($V(0) = 0$ and $V(x) > 0$ for all $x \ne 0$) and radially unbounded ($V(x) \to \infty$ as $\|x\|_2 \to \infty$, i.e., proper);
    - for every $x \in \mathbb{R}^n \setminus \{0\}$, whenever $L_g V(x) = 0$ one has $L_f V(x) < 0$ (equivalently, $\inf_{u \in \mathbb{R}^m} (L_f V(x) + L_g V(x) u) < 0$ for all $x \ne 0$).

2. **Small control property (SCP).** A CLF $V$ satisfies the **small control property** if for every $\varepsilon > 0$ there exists $\delta > 0$ such that for all $0 < \|x\|_2 < \delta$, there exists $u \in \mathbb{R}^m$ with $\|u\|_2 < \varepsilon$ and $L_f V(x) + L_g V(x) u < 0$.

3. **Exponentially stabilizing CLF (ES-CLF).** Given constants $c_1, c_2, c_3 > 0$, a $C^1$ function $V : D \to [0, \infty)$ is an **ES-CLF** on $D$ if $c_1 \|x\|_2^2 \le V(x) \le c_2 \|x\|_2^2$ and $\inf_{u \in \mathbb{R}^m} (L_f V(x) + L_g V(x) u) \le -c_3 V(x)$ for all $x \in D$.

## Expansion

Statement prerequisites:

- [Lyapunov's direct method and Lyapunov's instability theorem](../../../Analysis/ordinary-differential-equations/lyapunov-s-direct-method/lyapunov-s-direct-method-and-lyapunov-s-instability-theorem.md)

Proof prerequisites:

- [Lyapunov's direct method and Lyapunov's instability theorem](../../../Analysis/ordinary-differential-equations/lyapunov-s-direct-method/lyapunov-s-direct-method-and-lyapunov-s-instability-theorem.md)

## Background

- [Stabilizability by continuous stationary feedback](../../../Analysis/control-theory/nonlinear-controllability-and-stabilisation/is-locally-asymptotically-stabilizable.md): continuous feedback stabilizability notion.

## Sources

- E. D. Sontag, *A 'Universal' Construction of Artstein's Theorem on Nonlinear Stabilization*, Systems & Control Letters 13(2) (1989), 117–123, [doi:10.1016/0167-6911(89)90028-5](https://doi.org/10.1016/0167-6911(89)90028-5), Control Lyapunov functions and the small control property.
- E. D. Sontag, *Mathematical Control Theory: Deterministic Finite Dimensional Systems*, 2nd ed., Springer, 1998, [doi:10.1007/978-1-4612-0577-7](https://doi.org/10.1007/978-1-4612-0577-7), Chapter 5, Control-Lyapunov functions.
- A. D. Ames, X. Xu, J. W. Grizzle, and P. Tabuada, *Control Barrier Function Based Quadratic Programs for Safety Critical Systems*, IEEE Transactions on Automatic Control 62(8) (2017), 3861–3876, [doi:10.1109/TAC.2016.2638961](https://doi.org/10.1109/TAC.2016.2638961), exponentially stabilizing control Lyapunov functions.
