# Fixed-step Runge–Kutta trajectory

Given a field $f$, initial time $t₀$, step
$h∈ℝ$ and initial state $u$ in a real normed space, the trajectory is the sequence $u_0=u$,
$u_{n+1}=u_n+hΦ(t₀+nh,u_n;h)$ for every $n∈ℕ$.

## Sources

- Endre Süli, *Numerical Solution of Ordinary Differential Equations*, §2.3, equation (22), p. 9, gives the update on a finite forward grid with initial value $y(x₀)$. The extension to an arbitrary initial state, any real step, and every natural index is derived here.
