# Conductance-based synaptic current and effective membrane time constant

A conductance-based synapse injects current proportional to both a nonnegative time-varying synaptic conductance and the driving force relative to a reversal potential, simultaneously shortening the effective membrane time constant.

**Setting.** Consider a single-compartment membrane with capacitance $C_m > 0$, leak conductance $g_L > 0$, leak reversal potential $E_L \in \mathbb{R}$, and $M \ge 1$ synaptic channels with conductances $g_k : \mathbb{R} \to \mathbb{R}$, $g_k(t) \ge 0$ for all $k$ and $t$, and reversal potentials $E_k \in \mathbb{R}$. No regularity of the conductances and no global existence of solutions is assumed.

- The [synaptic current](synaptic-current.md) through a conductance $g$ at membrane potential $V$ with reversal potential $E$ is $g\,(V - E)$, counted positive when outward.
- Relative to the passive resting potential $E_L$, a reversal potential $E$ is [excitatory](excitatory.md) if $E_L < E$, [hyperpolarizing inhibitory](hyperpolarizing-inhibitory.md) if $E < E_L$, and [shunting inhibitory](shunting-inhibitory.md) if $E = E_L$.
- The [total conductance](total-conductance.md) is $G(t) = g_L + \sum_{k=1}^M g_k(t)$, and the [effective membrane time constant](effective-time-constant.md) is $\tau_{\mathrm{eff}}(t) = C_m / G(t)$.
- With an applied current $I_{\mathrm{app}}(t)$ counted positive inward, the subthreshold voltage follows the [membrane field](membrane-field.md)

$$
f(t, V) = \frac{-g_L (V - E_L) - \sum_{k=1}^M g_k(t)(V - E_k) + I_{\mathrm{app}}(t)}{C_m}.
$$

- The [reversal interval](reversal-interval.md) is the closed interval $[\min(E_L, E_1, \dots, E_M), \max(E_L, E_1, \dots, E_M)]$.

**Theorem.**

1. For every channel $k$, $E_k$ is excitatory if and only if $E_L < E_k$, hyperpolarizing inhibitory if and only if $E_k < E_L$, and shunting inhibitory if and only if $E_k = E_L$.
2. For every $t$: $g_L \le G(t)$, $G(t) > 0$, $\tau_{\mathrm{eff}}(t) > 0$ and $\tau_{\mathrm{eff}}(t) \le C_m / g_L = \tau_m$.
3. For every $k$, $t$ and $V$, the driving force reverses sign across $E_k$:
   - if $V < E_k$, then $V - E_k < 0$ and $g_k(t)(V - E_k) \le 0$;
   - if $E_k < V$, then $V - E_k > 0$ and $g_k(t)(V - E_k) \ge 0$;
   - $g_k(t)(V - E_k) = 0$ if and only if $g_k(t) = 0$ or $V = E_k$.
4. At a time $t$ with $g_k(t) = 0$ for every $k$: $\tau_{\mathrm{eff}}(t) = C_m / g_L$, and for every constant applied current $I$ and every $V$, $f(t, V) = (-g_L (V - E_L) + I)/C_m$, the passive RC membrane.
5. Let $a \le b$, and let $V$ be an integral curve of $f$ on $[a, b]$: for every $t \in [a, b]$, $V$ has derivative $f(t, V(t))$ at $t$ within $[a, b]$, one-sided at the endpoints. Then:
   - for every $t \in [a, b]$, $t \mapsto C_m V(t)$ has derivative $-g_L (V(t) - E_L) - \sum_k g_k(t)(V(t) - E_k) + I_{\mathrm{app}}(t)$ at $t$ within $[a, b]$;
   - if $I_{\mathrm{app}}(t) = 0$ for all $t \in [a, b]$ and $V(a)$ lies in the reversal interval, then $V(t)$ lies in the reversal interval for every $t \in [a, b]$.

## Sources

- P. Dayan and L. F. Abbott, *Theoretical Neuroscience*, MIT Press, 2001, Ch. 5, §5.8 (Synapses), Eqs. (5.33)–(5.35). <https://mitpress.mit.edu/9780262541855/theoretical-neuroscience/>
- W. Gerstner, W. M. Kistler, R. Naud, and L. Paninski, *Neuronal Dynamics*, Cambridge University Press, 2014, Ch. 3, §3.1. <https://doi.org/10.1017/CBO9781107447615>
