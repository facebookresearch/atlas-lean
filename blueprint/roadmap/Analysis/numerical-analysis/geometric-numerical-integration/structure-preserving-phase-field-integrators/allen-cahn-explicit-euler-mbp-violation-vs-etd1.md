# Allen–Cahn explicit Euler MBP violation versus unconditional stabilized ETD1

For the 1D Allen–Cahn equation $u_t = \varepsilon^2 u_{xx} + u - u^3$, explicit Euler violates the discrete maximum bound $|u^n| \le 1$ for every $\Delta t > 1/2$ on spatially uniform data (with explicit witness $u^0 \equiv 2/3$ violating $|u^1| \le 1$ for all $\Delta t > 1$), whereas stabilized ETD1 with $\kappa \ge 2$ preserves $|u^n| \le 1$ unconditionally.

Consider the one-dimensional Allen–Cahn equation $u_t = \varepsilon^2 u_{xx} + u - u^3$ ($\varepsilon > 0$) discretized on a uniform periodic or homogeneous-Neumann grid of spacing $h > 0$ using the standard three-point discrete Laplacian $(D_h u)_j = h^{-2}(u_{j+1} - 2 u_j + u_{j-1})$, with $L_h = \varepsilon^2 D_h$ and $f(u) = u - u^3$.

**(1) Explicit Euler violates discrete MBP for $\Delta t > 1/2$ (and every $\Delta t > 1$).** The explicit Euler step is $u^{n+1} = u^n + \Delta t (L_h u^n + u^n - (u^n)^3)$. On any spatially uniform state $u^0 \equiv c \in [-1, 1]$, $L_h u^0 = 0$ and the one-step map reduces to $g_{\Delta t}(c) = c + \Delta t (c - c^3)$, whose exact maximum over $[-1, 1]$ is

$$
\max_{|c| \le 1} \bigl|g_{\Delta t}(c)\bigr| = \begin{cases} 1 & \text{if } 0 < \Delta t \le \tfrac{1}{2}, \\[6pt] \dfrac{2}{3\sqrt{3}} \dfrac{(1 + \Delta t)^{3/2}}{\sqrt{\Delta t}} > 1 & \text{if } \Delta t > \tfrac{1}{2}, \end{cases}
$$

attained for $\Delta t > 1/2$ at the interior point $c^* = \sqrt{(1 + \Delta t)/(3 \Delta t)} \in (1/\sqrt{3}, 1)$. In particular, for the concrete uniform initial condition $u^0 \equiv \frac{2}{3} \in [-1, 1]$,

$$
u^1 \equiv \frac{2}{3} + \frac{10}{27} \Delta t,
$$

so $u^1 > 1$ for every $\Delta t > 9/10$, and $u^1 > \frac{28}{27} > 1$ for every $\Delta t > 1$, violating $|u^1| \le 1$ regardless of $\varepsilon$ and $h$. (For spatially non-uniform initial data, explicit Euler imposes an even stricter parabolic CFL restriction alongside the reaction barrier; $\Delta t = 1/2$ is the sharp threshold on spatially uniform data.)

**(2) Unconditional MBP preservation by stabilized ETD1.** Because $L_h = \varepsilon^2 D_h$ has diagonal entries $-2\varepsilon^2/h^2 \le 0$, nonnegative off-diagonals $\varepsilon^2/h^2$, and zero row sums, $\|e^{t L_h}\|_\infty \le 1$ for all $t \ge 0$. Choosing any $\kappa \ge 2 = \max_{|u|\le 1}(3u^2 - 1)$, the stabilized nonlinearity $N_\kappa(u) = (1 + \kappa) u - u^3$ is nondecreasing on $[-1, 1]$ with $|N_\kappa(u)| \le \kappa$, and for every $\Delta t > 0$ and every $u^n$ with $\|u^n\|_\infty \le 1$,

$$
\|u^{n+1}\|_\infty \le \bigl\|e^{\Delta t(L_h - \kappa I)}\bigr\|_\infty \|u^n\|_\infty + \int_0^{\Delta t} \bigl\|e^{(\Delta t - s)(L_h - \kappa I)}\bigr\|_\infty \|N_\kappa(u^n)\|_\infty\,ds \le e^{-\kappa \Delta t} + \bigl(1 - e^{-\kappa \Delta t}\bigr) = 1.
$$

Thus stabilized ETD1 preserves the discrete maximum bound principle $\|u^n\|_\infty \le 1$ unconditionally for every $\Delta t > 0$, $\varepsilon > 0$, and $h > 0$.

## Depends on

- [Du–Ju–Li–Qiao abstract discrete maximum bound principle for ETD schemes](du-ju-li-qiao-abstract-discrete-mbp-etd.md)
- [Theta-method for ordinary differential equations](../../euler-method/theta-method.md)

## Proof depends on

- [Du–Ju–Li–Qiao abstract discrete maximum bound principle for ETD schemes](du-ju-li-qiao-abstract-discrete-mbp-etd.md)

## Sources

- [Q. Du, L. Ju, X. Li and Z. Qiao, *Maximum Bound Principles for a Class of Semilinear Parabolic Equations and Exponential Time-Differencing Schemes*, SIAM Review 63(2) (2021), 317–359](https://doi.org/10.1137/19m1243750), Section 3.1.
- [Q. Du, L. Ju, X. Li and Z. Qiao, *Maximum Principle Preserving Exponential Time Differencing Schemes for the Nonlocal Allen–Cahn Equation*, SIAM J. Numer. Anal. 57(2) (2019), 875–898](https://doi.org/10.1137/18m118236x), Section 3, Lemma 3.3.
