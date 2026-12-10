# Algorithm for equilibrium transition dynamics with unconditional draws

This page describes the iterative procedure the source uses to compute a dynamic equilibrium of the economy of
[balanced growth with unconditional imitation draws](balanced-growth-with-unconditional-imitation-draws.md), with CRRA utility, from an
arbitrary initial distribution. It is stated as an algorithm. No claim is made that it converges, or how close its output is to an
equilibrium.

**Normalized objects.** For a reservation sequence $(m_t)$ with $g_t = m_{t+1}/m_t$, the normalized productivity is $\tilde z = z/m_t$. The
normalized conditional density above $m_t$ is $\tilde f_t(\tilde z) = m_tf_0(\tilde zm_t)/(1 - F_0(m_t))$ on $[1, \infty)$, with distribution function
$\tilde F_t$. Values are normalized as $V_t(z) = m_t\tilde V_t(z/m_t)$. The masses follow
$S_t = \bar S_t + (1 - \bar S_t)\tilde F_t(g_t)$ and $\bar S_{t+1} = S_t^2$. Output is

$$Y_t = m_t(1 - \bar S_t)\int_{g_t}^\infty\tilde z\tilde f_t(\tilde z)\,d\tilde z ,$$

and the
interest rate is $1/(1 + r_t) = \beta(Y_{t+1}/Y_t)^{-\gamma}$. The factor is $(1 - \bar S_t)$ because $\tilde f_t$ is conditional on $z > m_t$ and is not renormalized above $g_t$; on a balanced growth path it is
constant and cancels in $r_t$. The normalized Bellman equation is

$$\tilde V_t(\tilde z) = \max\Bigl\{(1 - \tau)\tilde z + \frac{g_t}{1 + r_t}\tilde V_{t+1}(\tilde z/g_t),\ \varsigma g_t + \frac{g_t}{1 + r_t}\Bigl[(1 - S_t)\!\int_{g_t}^\infty\!\tilde V_{t+1}(\tilde z'/g_t)\frac{\tilde f_t(\tilde z')}{1 - \tilde F_t(g_t)}d\tilde z' + S_t\tilde V_{t+1}(1)\Bigr]\Bigr\}.$$

The indifference condition at $\tilde z = g_t$ equates its two branches.

**Inputs.**

- The initial density $f_0$ and its distribution function $F_0$.
- The parameters $\alpha$ (the tail index of the limit), $\beta$, $\gamma$, $\tau$ and $\varsigma$.
- An initial minimum $m_0 > 0$, a horizon $T$, and a number $M$ of future indifference points.
- A terminal normalized value $\tilde V_T$. On the balanced growth path this is the closed form of the linked page, part 2. If growth stops,
  it is the value $(1 - \tau)\frac{1 + r}{r}\tilde z$ of producing forever.

- An initial guess $\tilde g = (g_t)_{t=0}^{T-1+M}$, with $g_t = g_\infty$ for $t \ge T$.

**State.** The current guess $\tilde g$.

**One iteration.**

1. *Forward pass.*
   - Set $m_t = m_0\prod_{t'<t}g_{t'}$, and compute $\tilde f_t$ and $\tilde F_t$ for $t = 0, \dots, T$.
   - Starting from $\bar S_0 = F_0(m_0)$, compute $(S_t, \bar S_t)$ by the mass recursions.
   - Compute $Y_t$ and $r_t$.
2. *Backward pass.* For $t = T - 1, \dots, 0$:
   - Evaluate $\tilde V_t$ by the normalized Bellman equation at the points $1, g_t, g_tg_{t+1}, \dots, \prod_{t'=0}^{M-1}g_{t+t'}$.
   - Take $\tilde V_t$ to be piecewise linear between these points and linear beyond the last.
   - Solve the indifference condition for a new $g'_t$. In this solve, $S_t$ and $r_t$ are recomputed as functions of the candidate $g$, with
     $\bar S_t$ held fixed.

3. *Update and stop.* If $(g'_t)$ is within a chosen tolerance of $\tilde g$ in a chosen norm, stop and output $(g'_t)$ with the implied $(m_t)$,
   $(S_t, \bar S_t)$ and $(r_t)$. Otherwise replace $\tilde g$ by a convex combination of $\tilde g$ and $(g'_t)$ and repeat.

**Source advice not part of the definition.**

- If the output has $m_1 \le m_0$, lower $m_0$.
- Use the closed-form terminal value or value-function iteration.
- Avoid splines, because $\tilde V$ is piecewise linear with kinks at the points.
- Add a finer grid for the backward induction.
- Compute densities through logarithms or closed-form truncations, to avoid 0/0 in the tail.
- Use piecewise or Gauss–Laguerre quadrature.
- Check at termination that $\tilde f_T$ is close to its limit.

**Held results.**

- The calibration: an annualized growth rate of 3.28 percent with $\gamma = 1$, $\beta = 0.95$, $\alpha = 1.5$, $\tau = 0.3$ and the stated $\varsigma$.
- The Fréchet example, with its figures and its statement that the path converges to the balanced growth path with shape $\alpha$, independent
  of the scale.

- The bounded-Pareto example. Its numbers are $1 - \tilde F_2(3) = 0.1924$ and $1 - \tilde F_{400}(3) = 0.1455$, and an expectation ratio of $0.955$.

These are outputs of the procedure, whose convergence and accuracy are not established. The convergence statement is discussed on
[growth stops with a bounded productivity distribution, and stationary no-search states](growth-stops-with-a-bounded-or-thin-tailed-productivity-distribution.md).
The Fréchet and bounded-Pareto densities (H5)–(H9) are definitions used only by these examples.

## Depends on

- [Balanced growth with unconditional imitation draws](balanced-growth-with-unconditional-imitation-draws.md)
- [CRRA (isoelastic) utility](../../../choice-and-utility/arrow-pratt-measures-of-risk-aversion/crra-utility.md)

## Proof depends on

None.

## Sources

- J. Perla and C. Tonetti, "Equilibrium imitation and growth", *Journal of Political Economy* 122(1):52–76, 2014, <https://doi.org/10.1086/674362>:
    - online Appendix H, Sections A–B, equations (H1)–(H4) and footnotes 27–29 (copy pp.44–45);
    - Sections C–E, equations (H5)–(H9) and footnotes 30–31 (copy pp.46–48);
    - online Appendix F, equations (F8), (F21)–(F25), and Appendix G, (G16)–(G22).
