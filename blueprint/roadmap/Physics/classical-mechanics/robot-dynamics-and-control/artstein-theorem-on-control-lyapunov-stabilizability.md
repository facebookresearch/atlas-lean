# Artstein's theorem on control-Lyapunov stabilizability

A smooth control-affine system $\dot x = f(x) + g(x) u$ ($f(0) = 0$) admits a globally asymptotically stabilizing feedback law that is smooth away from the origin and continuous at the origin if and only if it possesses a smooth proper Control Lyapunov Function satisfying the small control property.

Let $f : \mathbb{R}^n \to \mathbb{R}^n$ and $g : \mathbb{R}^n \to \mathbb{R}^{n \times m}$ be smooth with $f(0) = 0$, and consider $\dot x = f(x) + g(x) u$ ($u \in \mathbb{R}^m$). Call a feedback $k : \mathbb{R}^n \to \mathbb{R}^m$ **almost smooth** if $k$ is $C^\infty$ on $\mathbb{R}^n \setminus \{0\}$, continuous on all of $\mathbb{R}^n$, and satisfies $k(0) = 0$.

**Theorem (Artstein, 1983).** The following two conditions are equivalent:

1. **Almost-smooth global stabilizability.** There exists an almost-smooth feedback law $k : \mathbb{R}^n \to \mathbb{R}^m$ such that the origin $x = 0$ is globally asymptotically stable for the closed-loop system $\dot x = f(x) + g(x) k(x)$.

2. **CLF with small control property.** There exists a smooth, positive-definite, radially unbounded Control Lyapunov Function $V : \mathbb{R}^n \to [0, \infty)$ for $\dot x = f(x) + g(x) u$ that satisfies the small control property.

**Proof.** $(1 \Rightarrow 2)$: If $k$ is almost smooth and globally asymptotically stabilizes $\dot x = f(x) + g(x) k(x)$, Kurzweil's converse Lyapunov theorem (as presented in Sontag 1998, Chapter 5) yields a smooth, positive-definite, radially unbounded Lyapunov function $V$ satisfying $\nabla V(x)^\top (f(x) + g(x) k(x)) < 0$ for every $x \ne 0$; continuity of $k$ at $0$ with $k(0) = 0$ directly supplies the small control property. $(2 \Rightarrow 1)$: Given a smooth proper CLF $V$ satisfying the small control property, Sontag's universal feedback formula constructs an explicit almost-smooth feedback law $k : \mathbb{R}^n \to \mathbb{R}^m$ rendering $V$ a strict global Lyapunov function and globally asymptotically stabilizing the origin.

## Depends on

- [Control Lyapunov function for control-affine systems](control-lyapunov-function-for-control-affine-systems.md)

## Proof depends on

- [Control Lyapunov function for control-affine systems](control-lyapunov-function-for-control-affine-systems.md)
- [Sontag's universal stabilizing feedback formula](sontag-universal-stabilizing-feedback-formula.md)

## Sources

- Z. Artstein, *Stabilization with Relaxed Controls*, Nonlinear Analysis: Theory, Methods & Applications 7(11) (1983), 1163–1173, [doi:10.1016/0362-546x(83)90049-4](https://doi.org/10.1016/0362-546x(83)90049-4), stabilization via control Lyapunov functions.
- E. D. Sontag, *A 'Universal' Construction of Artstein's Theorem on Nonlinear Stabilization*, Systems & Control Letters 13(2) (1989), 117–123, [doi:10.1016/0167-6911(89)90028-5](https://doi.org/10.1016/0167-6911(89)90028-5), universal construction of Artstein's theorem.
- E. D. Sontag, *Mathematical Control Theory: Deterministic Finite Dimensional Systems*, 2nd ed., Springer, 1998, [doi:10.1007/978-1-4612-0577-7](https://doi.org/10.1007/978-1-4612-0577-7), Chapter 5, Artstein's theorem and Kurzweil's converse Lyapunov theorem.
