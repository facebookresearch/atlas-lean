# Carathéodory solutions of linear systems with locally integrable inputs

Let $A \in \mathbb{R}^{n \times n}$ and $B \in \mathbb{R}^{n \times m}$, let $a < b$, let $u : [a, b] \to \mathbb{R}^m$ be Lebesgue integrable, and let $x_0 \in \mathbb{R}^n$. Call $x : [a, b] \to \mathbb{R}^n$ a **Carathéodory solution** of $\dot x = Ax + Bu$, $x(a) = x_0$, if $x$ is absolutely continuous, $x(a) = x_0$, and $\dot x(t) = A x(t) + B u(t)$ for almost every $t \in [a, b]$; equivalently, $x(t) = x_0 + \int_a^t (A x(s) + B u(s))\, ds$ for every $t$.

1. **Existence.** $x(t) = e^{(t - a)A} x_0 + \int_a^t e^{(t - s)A} B u(s)\, ds$ is a Carathéodory solution.
2. **Uniqueness.** It is the only one.
3. **Continuous dependence.** If $x$ and $\tilde x$ are the solutions for inputs $u$ and $\tilde u$ and initial states $x_0$ and $\tilde x_0$, then $\sup_{[a, b]}\|x - \tilde x\| \le e^{(b - a)\|A\|}\big(\|x_0 - \tilde x_0\| + \|B\|\int_a^b \|u - \tilde u\|\big)$.

## Remarks

**The source's version.** Sontag writes: "More generally, the solution of a nonhomogeneous equation $\dot\xi = A(t)\xi + \nu$, $\xi(\sigma_0) = x_0$ (C.25) on the interval $[\sigma_0, t]$, where $\nu$ is any locally integrable $n$-vector of functions, is given by the variation of parameters formula $\xi(t) = \Phi(t,\sigma_0)x_0 + \int_{\sigma_0}^{t}\Phi(t,s)\nu(s)\,ds$ (C.26) also in terms of the fundamental solution. This formula can be verified by derivation; it is well defined because continuity of $\Phi$ implies that the integrand is locally integrable." (Appendix C.4, p. 488), where "We denote by $\Phi(\tau,\sigma)$ the solution of (C.24) at time $\tau$, that is, $X(\tau)$", for the matrix equation "$\dot X(t) = A(t)X(t)$, $X(\sigma) = I$" (C.24), and "$\Phi$ is the fundamental solution associated to $A$" (Appendix C.4, pp. 487–488).

The source states (C.26) for a matrix function $A(\cdot)$ of locally essentially bounded measurable functions and a locally integrable $\nu$; the statement takes $A$ constant, $\nu = Bu$ with $u$ integrable on $[a, b]$, and writes the solution with $e^{(t - s)A}$. Of continuous dependence, Sontag's Theorem 55 states: "Let $\alpha : I \to \mathbb{R}_+$ be an integrable function, where $I = [\sigma, \tau]$ is a bounded closed interval in $\mathbb{R}$, $X$ an open subset of $\mathbb{R}^n$, and $D$ a positive real number. Suppose that $f$ and $h$ are two mappings $I \times X \to \mathbb{R}^n$ which satisfy the hypotheses of Theorem 54 (namely (H1), (H2), and the local Lipschitz and integrability properties), and that $\xi : I \to X$ is a solution of $\dot\xi(t) = f(t,\xi(t))$ such that the $D$-neighborhood of its range [...] is included in $X$." With $H(t) := \int_\sigma^t h(s,\xi(s))\,ds$ and $H := \sup_{t \in I}\|H(t)\|$, under its assumption (C.17) and the Lipschitz bound (C.18) on $g := f + h$, it concludes: "Then, the solution $\zeta$ of the perturbed equation $\dot\zeta = g(t,\zeta) = f(t,\zeta) + h(t,\zeta)$, $\zeta(\sigma) = z^0$ (C.19) exists on the entire interval $[\sigma, \tau]$, and is uniformly close to the original solution in the following sense:", namely its bound (C.20) (Appendix C.3, p. 486). Theorem 55 is stated for general $f$ and $h$; part 3 gives an explicit bound for the linear system.

## Background

- [Duhamel's formula (variation of constants)](../duhamel-variation-of-constants.md): the classical case of continuous forcing

## Sources

- E. D. Sontag, *Mathematical Control Theory: Deterministic Finite Dimensional Systems*, 2nd ed., Texts in Applied Mathematics 6, Springer, 1998, <http://www.sontaglab.org/FTPDIR/sontag_mathematical_control_theory_springer98.pdf>, Appendix C.3, Theorem 55, (C.17)–(C.20) (p. 486); Appendix C.4, (C.24)–(C.26), the variation of parameters formula (C.26) for $\dot\xi = A(t)\xi + \nu$ with $\nu$ locally integrable on $[\sigma_0, t]$, "verified by derivation" (p. 488), within the Carathéodory solution concept of Appendix C.
