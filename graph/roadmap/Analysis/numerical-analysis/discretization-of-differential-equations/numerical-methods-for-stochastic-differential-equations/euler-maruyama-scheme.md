# Euler–Maruyama scheme and its continuous interpolation

Fix $T > 0$, an integer $N \ge 1$, the step $\Delta = T/N$ and the grid points $t_k = k\Delta$ for $k = 0, \dots, N$. Let $a, b : [0, T] \times \mathbb{R} \to \mathbb{R}$ be Borel measurable functions, let $B = (B_t)_{t \in [0, T]}$ be a real Brownian motion on a probability space $(\Omega, \mathcal{F}, P)$, and let $\widehat X_0$ be a real random variable on the same space. The *Euler–Maruyama scheme* with step $\Delta$ for the equation $dX_t = a(t, X_t)\,dt + b(t, X_t)\,dB_t$, driven by $B$ and started at $\widehat X_0$, is the sequence of random variables $\widehat X_{t_0}, \dots, \widehat X_{t_N}$ with $\widehat X_{t_0} = \widehat X_0$ and

$$\widehat X_{t_{k+1}} = \widehat X_{t_k} + a(t_k, \widehat X_{t_k})\,\Delta + b(t_k, \widehat X_{t_k})\,(B_{t_{k+1}} - B_{t_k}), \qquad k = 0, \dots, N-1.$$

Its *continuous interpolation* is the process $(\widehat X_t)_{t \in [0, T]}$ given, for $k = 0, \dots, N-1$ and $t \in [t_k, t_{k+1}]$, by

$$\widehat X_t = \widehat X_{t_k} + a(t_k, \widehat X_{t_k})\,(t - t_k) + b(t_k, \widehat X_{t_k})\,(B_t - B_{t_k}).$$

At $t = t_{k+1}$ the right-hand side equals $\widehat X_{t_{k+1}}$ by the recursion, so the formulas of two adjacent intervals agree at their common grid point and the interpolation passes through the values of the scheme. Both objects are built path by path from $\widehat X_0$ and $B$; no Lipschitz, growth or independence condition is needed to define them. Allowing any Borel measurable coefficients and any initial value $\widehat X_0$ is this page's choice: Larsson takes continuous coefficients (§1.1, (3)) and an initial value with $\widehat X_0 \approx X_0$ (§1.2, (18)). The case $N = 1$ is a single step, $\widehat X_T = \widehat X_0 + a(0, \widehat X_0)\,T + b(0, \widehat X_0)\,(B_T - B_0)$.

## Remarks

The source's claims beyond the statement above.

- Larsson (§1.2, (16) and (18)–(19)) defines the scheme on a general mesh $0 = t_0 < \dots < t_N = T$ with steps $h_n = t_{n+1} - t_n$ and maximal step at most $1$; this page takes the uniform mesh $h_n = \Delta$. He writes the coefficients as $\mu(x, t)$, $\sigma(x, t)$ and the scheme as $Y_n$, and notes that the increments are $\sqrt{h_n}\,\xi_n$ with independent standard Gaussian $\xi_n$.
- Larsson (§1.2, (20)–(21)) states that the interpolation is continuous on $[0, T]$, agrees with the scheme at the mesh points, and satisfies $\widehat X_t = \widehat X_0 + \int_0^t \bar a(s)\,ds + \int_0^t \bar b(s)\,dB_s$ for $t \in [0, T]$, where $\bar a(s) = a(t_k, \widehat X_{t_k})$ and $\bar b(s) = b(t_k, \widehat X_{t_k})$ for $s \in (t_k, t_{k+1})$ are the coefficients frozen at the left grid point. Larsson states this integral form without naming a filtration or the integrability of $\bar b$; [Strong error bound for the Euler–Maruyama scheme](euler-maruyama-strong-error-bound.md) states conditions under which it holds with Itô integrals.
- Higham (§4, (4.3)) gives the scheme for an autonomous equation on the same uniform grid, and notes that with no noise term and a constant initial value it reduces to Euler's method for the ordinary differential equation.

## Depends on

- [Existence of Brownian motion](../../../../Probability/stochastic-calculus/construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/exists-is-brownian-real.md), whose statement gives the defining properties of a Brownian motion.

## Proof depends on

None.

## Related topics

- [Euler method](../euler-method/README.md): the deterministic scheme that this one extends.

## Sources

- S. Larsson, *Numerical Methods for Stochastic ODEs*, Chalmers University of Technology, Halmstad course notes, revised February 10, 2009, <https://www.math.chalmers.se/~stig/underv/halmstad/NumericalLectureNotes.pdf>: §1.2, the mesh (16), the scheme (18)–(19) and the interpolation (20)–(21).
- D. J. Higham, An algorithmic introduction to numerical simulation of stochastic differential equations, *SIAM Review* 43 (2001), 525–546, author copy <https://www.maths.ed.ac.uk/~dhigham/Publications/P42.pdf>: §4, the Euler–Maruyama method (4.3) and its deterministic case.
