# Somers-Kopell rapid synchronization through fast threshold modulation

Two relaxation oscillators coupled through fast excitatory synapses synchronize within a single cycle: jumps between branches of the slow manifold compress time differences, giving contraction far faster than weak-coupling phase models predict.

Let $\dot v_i = f(v_i, w_i) + \alpha\, s_j$, $\dot w_i = \varepsilon g(v_i, w_i)$ for $i \ne j \in \{1, 2\}$ with identical relaxation oscillators (cubic $v$-nullclines, $0 < \varepsilon \ll 1$), fast excitatory synapses $s_j = H(v_j - \theta)$ and strength $\alpha > 0$, so that excitation shifts the cubic nullcline (fast threshold modulation). Measure the separation of the two cells in the time metric along the slow branches.

**Theorem (Somers and Kopell, 1993).** Under the hypotheses above, in the singular limit the synchronous solution is stable and attracts an open set of initial conditions; when the leading cell jumps, the follower is pulled across within the same fast phase, and the time difference after one cycle satisfies

$$
\Delta t_{\mathrm{after}} \le \kappa\, \Delta t_{\mathrm{before}}, \qquad 0 \le \kappa < 1 ,
$$

with a compression factor $\kappa$ determined by the ratio of slow speeds on the coupled and uncoupled branches at the jump points, which can be much smaller than one, so synchrony is reached in a few cycles.

## Depends on

None.

## Proof depends on

- [Poincaré–Bendixson theorem](../../../../Dynamics/low-dimensional-dynamics/poincar-bendixson-theorem/poincare-bendixson.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Singular relaxation-oscillator model with fast threshold modulation coupling.
2. Time-metric analysis of jumps and compression at branch transitions.
3. Contraction of the time difference and stability of synchrony.

## Sources

- [D. Somers and N. Kopell, *Rapid synchronization through fast threshold modulation*, Biol. Cybern. 68 (1993), 393-407](https://doi.org/10.1007/BF00198772)
