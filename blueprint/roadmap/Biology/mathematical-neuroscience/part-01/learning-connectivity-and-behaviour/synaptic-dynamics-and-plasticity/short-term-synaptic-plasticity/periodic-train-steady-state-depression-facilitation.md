# Steady-state efficacy of a Tsodyks–Markram synapse under periodic spiking

Under a regular presynaptic spike train of constant frequency, the Tsodyks–Markram utilization recurrence is a strict affine contraction and the coupled resource–utilization map converges exponentially to a unique closed-form steady state.

**Theorem.** Drive the Tsodyks–Markram synapse ($U \in (0, 1]$, $\tau_D > 0$, $\tau_F > 0$, $A > 0$) with a periodic spike train of constant firing rate $f > 0$ and interspike interval $T = 1/f$. Write $e_F = e^{-1/(f\tau_F)} \in (0, 1)$ and $e_D = e^{-1/(f\tau_D)} \in (0, 1)$. Then the post-spike utilization $u_k^+$ and pre-spike resource $x_k^-$ satisfy the exact discrete recurrence

$$
u_{k+1}^+ = U + (1 - U)e_F\, u_k^+, \qquad x_{k+1}^- = (1 - e_D) + (1 - u_k^+)e_D\, x_k^-,
$$

and for every initial state $(x_1^-, u_1^+) \in [0, 1]^2$, the sequence converges exponentially as $k \to \infty$ to the unique fixed point

$$
u_\infty^+(f) = \frac{U}{1 - (1 - U)e_F} \in [U, 1], \qquad x_\infty^-(f) = \frac{1 - e_D}{1 - (1 - u_\infty^+(f))e_D} \in (0, 1).
$$

The steady-state per-spike synaptic efficacy is $E_\infty(f) = A\, u_\infty^+(f)\, x_\infty^-(f)$.

**Derivation.** Integrating $\dot{u} = -u/\tau_F$ over $T = 1/f$ gives $u_{k+1}^- = u_k^+ e_F$, and the jump gives $u_{k+1}^+ = U + (1 - U)e_F u_k^+$. Since $0 \le (1 - U)e_F < 1$, the map is a strict affine contraction with unique fixed point $u_\infty^+(f) \in [U, 1]$ and denominator $1 - (1 - U)e_F \ge U > 0$. Integrating $\dot{x} = (1 - x)/\tau_D$ from $x_k^+ = (1 - u_k^+)x_k^-$ yields $x_{k+1}^- = 1 - e_D + (1 - u_k^+)e_D x_k^-$. Because $0 \le (1 - u_k^+)e_D \le e_D < 1$ uniformly and $u_k^+ \to u_\infty^+(f)$, $x_k^-$ converges exponentially to $x_\infty^-(f)$ with denominator $1 - (1 - u_\infty^+(f))e_D \ge 1 - e_D > 0$.

## Depends on

- [Tsodyks–Markram model of short-term synaptic depression and facilitation](tsodyks-markram-synaptic-dynamics.md)

## Proof depends on

- [Tsodyks–Markram model of short-term synaptic depression and facilitation](tsodyks-markram-synaptic-dynamics.md)

## Sources

- M. Tsodyks, K. Pawelzik, and H. Markram, "Neural networks with dynamic synapses," *Neural Computation* 10(4) (1998), 821–835, Eqs. (2.2)–(2.3). <https://doi.org/10.1162/089976698300017502>
- L. F. Abbott, J. A. Varela, K. Sen, and S. B. Nelson, "Synaptic depression and cortical gain control," *Science* 275(5297) (1997), 221–224. <https://doi.org/10.1126/science.275.5297.221>
