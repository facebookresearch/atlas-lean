# Conductance-based synapses: total conductance, time-constant bound and reversal-interval invariance

Let $C_m > 0$, $g_L > 0$ and $E_L \in \mathbb{R}$, and let $M \ge 1$ synaptic channels have conductances $g_k(t) \ge 0$ for all $t$ and reversal potentials $E_k \in \mathbb{R}$. Then:

1. For each $k$, the synapse is [excitatory](excitatory.md) exactly when $E_L < E_k$, [hyperpolarizing inhibitory](hyperpolarizing-inhibitory.md) exactly when $E_k < E_L$, and [shunting inhibitory](shunting-inhibitory.md) exactly when $E_k = E_L$.
2. For every $t$, the [total conductance](total-conductance.md) satisfies $g_L \le g_L + \sum_k g_k(t)$ and is positive, and the [effective time constant](effective-time-constant.md) satisfies $0 < C_m / (g_L + \sum_k g_k(t)) \le C_m / g_L$.
3. For every $k$, $t$ and $V$: if $V < E_k$ then $V - E_k < 0$ and the [synaptic current](synaptic-current.md) $g_k(t)(V - E_k)$ is at most $0$; if $E_k < V$ then $V - E_k > 0$ and the current is at least $0$; and the current is $0$ exactly when $g_k(t) = 0$ or $V = E_k$.
4. At any $t$ with every $g_k(t) = 0$, the effective time constant equals $C_m / g_L$, and for every constant applied current $I$ the [membrane field](membrane-field.md) at $t$ is $(-g_L(V - E_L) + I)/C_m$.
5. For $a \le b$ and any applied current $I_{\mathrm{app}}$, every integral curve $V$ of the membrane field on $[a, b]$ (with one-sided derivatives at the endpoints) satisfies $C_m V'(t) = -g_L(V(t) - E_L) - \sum_{k=1}^M g_k(t)(V(t) - E_k) + I_{\mathrm{app}}(t)$ on $[a, b]$; and if $I_{\mathrm{app}} = 0$ on $[a, b]$ and $V(a)$ lies in the [reversal interval](reversal-interval.md) $[\min(E_L, E_1, \dots, E_M), \max(E_L, E_1, \dots, E_M)]$, then $V(t)$ stays in it for all $t \in [a, b]$.

## Sources

- P. Dayan and L. F. Abbott, *Theoretical Neuroscience*, MIT Press, 2001, Ch. 5, §5.8 (Synapses), Eqs. (5.33)–(5.35). <https://mitpress.mit.edu/9780262541855/theoretical-neuroscience/>
- W. Gerstner, W. M. Kistler, R. Naud, and L. Paninski, *Neuronal Dynamics*, Cambridge University Press, 2014, Ch. 3, §3.1. <https://doi.org/10.1017/CBO9781107447615>
