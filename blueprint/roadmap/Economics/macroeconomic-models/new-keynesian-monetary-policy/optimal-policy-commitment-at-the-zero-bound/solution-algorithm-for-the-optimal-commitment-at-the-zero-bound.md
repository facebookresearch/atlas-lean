# Solution algorithm for the optimal commitment at the zero bound

This page states the procedure the source uses to compute the optimal commitment of
[optimal targeting rule at the zero bound](optimal-targeting-rule-at-the-zero-bound.md) for a natural rate that is $r_L$ from date $0$ and returns to its
steady state at a random date $\tau \in \{1, \dots, S\}$, with probability $\alpha_t$ of returning at $t$ and with certain return by a final date $S$. It is stated
as an algorithm; no claim is made that the iteration in step 4 converges or that its output is unique.

**Unknowns.** For each return date $\tau$, a number $k_\tau \ge 0$ of further periods during which $i_t = 0$ after the natural rate has returned. Write
$Z_t = (\pi_t, x_t)^\top$ and $P_t = (\varphi_{1t}, \varphi_{2t})^\top$.

**Steps.**

1. *After the zero bound stops binding* ($t \ge \tau + k_\tau$). Here $\varphi_{1t} = 0$, and the IS, aggregate-supply and first-order conditions form a linear system
   $\binom{\mathbb{E}_tZ_{t+1}}{P_t} = M\binom{Z_t}{P_{t-1}}$. If $M$ has exactly two eigenvalues outside the unit circle, take its unique bounded solution
   $P_t = \Lambda_0P_{t-1}$, $Z_t = \Omega_0P_{t-1}$.

2. *After the return, while the bound still binds* ($\tau \le t < \tau + k_\tau$). Here $i_t = 0$ and the IS relation holds with equality at the steady-state natural
   rate. The perfect-foresight system $P_t = AP_{t-1} + BZ_{t+1} + M'$, $Z_t = CP_{t-1} + DZ_{t+1} + V$ is solved backward from $j = 0$, the coefficients of
   $P = \Lambda_jP_{-} + \Theta_j$ and $Z = \Omega_jP_{-} + \Psi_j$ being given by
   $\Lambda_j = (I - B\Omega_{j-1})^{-1}A$, $\Omega_j = C + D\Omega_{j-1}\Lambda_j$, and the corresponding constant terms.

3. *Before the return* ($t < \tau$). The low-state values solve a time-varying linear system whose expectations mix the low state (probability $1 - \alpha_{t+1}$) and
   the step-2 solution for $k_{t+1}$ (probability $\alpha_{t+1}$). Solve it backward from $t = S - 1$ with terminal condition $B_{S-1} = D_{S-1} = 0$ to obtain
   $\tilde P_t = \Lambda_t\tilde P_{t-1} + \Theta_t$ and $\tilde Z_t = \Omega_t\tilde P_{t-1} + \Psi_t$, then run forward from $\tilde P_{-1} = 0$.

4. *Finding $\{k_\tau\}$.* Start from a common value $k_\tau = \bar k$, the smallest for which the resulting path never violates $i_t \ge 0$. Then, for
   $\tau = S, S - 1, \dots, 1$ in turn, replace $k_\tau$ by the smallest value for which the zero bound is never violated, holding the others fixed. Repeat the
   sweep from the new sequence until it no longer changes.

**Output.** The state-contingent paths of $(\pi_t, x_t, i_t, \varphi_{1t}, \varphi_{2t})$ for every return date $\tau$.

The source applies the same steps, suitably modified, to a constant price-level target and to a constant inflation target. It reports that its implementation of step 4 converged in its
application and that the result satisfied all the necessary conditions; that is a numerical observation and is held.

## Depends on

- [Optimal targeting rule at the zero bound](optimal-targeting-rule-at-the-zero-bound.md)

## Sources

- G. B. Eggertsson and M. Woodford, "The zero bound on interest rates and optimal monetary policy", *Brookings Papers on Economic Activity* 2003(1):139–233, <https://doi.org/10.1353/eca.2003.0010>, Appendix A, equations (A1)–(A8) (printed pp.207–211).
