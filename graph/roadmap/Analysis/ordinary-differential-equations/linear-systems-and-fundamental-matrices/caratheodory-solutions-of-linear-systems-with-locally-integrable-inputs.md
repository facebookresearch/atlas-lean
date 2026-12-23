# Carathéodory solutions of linear systems with locally integrable inputs

Let $A \in \mathbb{R}^{n \times n}$ and $B \in \mathbb{R}^{n \times m}$, let $a < b$, let $u : [a, b] \to \mathbb{R}^m$ be Lebesgue integrable, and let $x_0 \in \mathbb{R}^n$. Call $x : [a, b] \to \mathbb{R}^n$ a **Carathéodory solution** of $\dot x = Ax + Bu$, $x(a) = x_0$, if $x$ is absolutely continuous, $x(a) = x_0$, and $\dot x(t) = A x(t) + B u(t)$ for almost every $t \in [a, b]$; equivalently, $x(t) = x_0 + \int_a^t (A x(s) + B u(s))\, ds$ for every $t$.

1. **Existence.** $x(t) = e^{(t - a)A} x_0 + \int_a^t e^{(t - s)A} B u(s)\, ds$ is a Carathéodory solution.
2. **Uniqueness.** It is the only one.
3. **Continuous dependence.** If $x$ and $\tilde x$ are the solutions for inputs $u$ and $\tilde u$ and initial states $x_0$ and $\tilde x_0$, then $\sup_{[a, b]}\|x - \tilde x\| \le e^{(b - a)\|A\|}\big(\|x_0 - \tilde x_0\| + \|B\|\int_a^b \|u - \tilde u\|\big)$.

## Remarks

The source's claims beyond the statement above. Sontag states the variation of parameters formula (C.26) for $\dot\xi = A(t)\xi + \nu$, $\xi(\sigma^0) = x^0$ (C.25), where $A(\cdot)$ is an $n \times n$ matrix of locally essentially bounded measurable functions and $\nu$ is locally integrable: the solution is $\xi(t) = \Phi(t, \sigma^0)x^0 + \int_{\sigma^0}^t \Phi(t, s)\nu(s)\,ds$, where the fundamental solution $\Phi(\tau, \sigma)$ is the value at time $\tau$ of the solution $X$ of $\dot X(t) = A(t)X(t)$, $X(\sigma) = I$ (C.24) (Appendix C.4, pp. 487–488). The statement above takes $A$ constant, for which $\Phi(\tau, \sigma) = e^{(\tau - \sigma)A}$ (Lemma/Exercise C.4.1(e), p. 488), and $\nu = Bu$ with $u$ integrable on $[a, b]$.

His Theorem 55 (Appendix C.3, p. 486) proves continuous dependence for a general equation $\dot\xi = f(t, \xi)$ on a bounded closed interval $\mathcal I = [\sigma, \tau]$, with states in an open set $\mathcal X \subseteq \mathbb{R}^n$. Let $f$ and a perturbation $h$, both maps from $\mathcal I \times \mathcal X$ to $\mathbb{R}^n$, satisfy the hypotheses of his Theorem 54, let $\underline\alpha : \mathcal I \to \mathbb{R}_{\ge 0}$ be integrable and $D > 0$, let $\xi$ be a solution whose closed $D$-neighbourhood of its range lies in $\mathcal X$, and let $\underline H = \sup_{t \in \mathcal I}\|H(t)\|$ for $H(t) = \int_\sigma^t h(s, \xi(s))\,ds$. If $\max\{\underline H, \|\xi(\sigma) - z^0\|\} \le \frac{D}{2}\, e^{-\int_\sigma^\tau \underline\alpha(s)\,ds}$ (C.17) and $g = f + h$ satisfies $\|g(t, x) - g(t, z)\| \le \underline\alpha(t)\,\|x - z\|$ for all $x, z \in \mathcal X$ and $t \in \mathcal I$ (C.18), then the solution $\zeta$ of $\dot\zeta = g(t, \zeta)$, $\zeta(\sigma) = z^0$ (C.19) exists on all of $\mathcal I$, and $\|\xi - \zeta\|_\infty \le \big(\|\xi(\sigma) - z^0\| + \underline H\big)\, e^{\int_\sigma^\tau \underline\alpha(s)\,ds}$ (C.20). Part 3 gives a bound of this form for the linear system, with no smallness assumption such as (C.17).

## Background

- [Duhamel's formula (variation of constants)](../duhamel-variation-of-constants.md): the classical case of continuous forcing

## Sources

- E. D. Sontag, *Mathematical Control Theory: Deterministic Finite Dimensional Systems*, 2nd ed., Texts in Applied Mathematics 6, Springer, 1998, <http://www.sontaglab.org/FTPDIR/sontag_mathematical_control_theory_springer98.pdf>, Appendix C.3, Theorem 55 and (C.17)–(C.20) (p. 486); Appendix C.4, (C.24)–(C.26) and Lemma/Exercise C.4.1(e) (pp. 487–488), the variation of parameters formula (C.26) for $\dot\xi = A(t)\xi + \nu$ with $\nu$ locally integrable, within the Carathéodory solution concept of Appendix C.
