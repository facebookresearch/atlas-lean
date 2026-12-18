# Hambly-Ledger-Sojmark physical solutions of McKean-Vlasov equations with positive feedback

For the hitting-time McKean-Vlasov problem with positive feedback that models excitatory integrate-and-fire networks, physical solutions with minimal jumps exist for all time, arise as limits of the particle systems, and jump exactly when a minimality condition is triggered.

Let $X_t = X_0 + W_t - \alpha L_t$, $L_t = \mathbb{P}(\tau \le t)$, $\tau = \inf\{t \ge 0 : X_t \le 0\}$, with $\alpha > 0$, Brownian motion $W$ and $X_0 > 0$ having a bounded density. A solution is physical if its jumps satisfy $\Delta L_t = \inf\{x > 0 : \mathbb{P}(\tau \ge t, X_{t-} \in (0, \alpha x]) < x\}$ at every $t$.

**Theorem (Hambly, Ledger and Sojmark, 2019).** Under the hypotheses above, a physical solution exists on $[0, \infty)$, every limit point of the empirical loss processes of the associated finite particle systems is a physical solution, and $L$ jumps at time $t$ only if

$$
\exists\, x > 0 : \ \mathbb{P}\big(\tau \ge t, \ X_{t-} \in (0, \alpha y]\big) \ge y \quad \text{for all } y \in (0, x] ,
$$

i.e. exactly when enough mass sits near the boundary that removing it triggers a cascade; between jumps $L$ is continuous and the solution is unique where the jump condition is never triggered.

## Depends on

- [Delarue-Inglis-Rubenthaler-Tanre global solvability of McKean-Vlasov integrate-and-fire networks](delarue-inglis-rubenthaler-tanre-mckean-vlasov-if-solvability.md)

## Proof depends on

- [McKean–Vlasov equation for multi-population neural networks](../../part-01/part-03/mean-field-limits-of-conductance-based-networks/mckean-vlasov-equation-for-multi-population-neural-networks.md)
- [Weak convergence implies convergence of integrals](../../../../Probability/random-fields/weak-and-monotone-limits-on-configuration-space/tendsto-integral.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Hitting-time McKean-Vlasov problem with positive feedback and its particle approximation.
2. The physical jump condition and existence of physical solutions for all time.
3. Particle-system limits and characterization of blow-up times.

## Sources

- [B. Hambly, S. Ledger and A. Sojmark, *A McKean-Vlasov equation with positive feedback and blow-ups*, Ann. Appl. Probab. 29 (2019), 2338-2373](https://doi.org/10.1214/18-aap1455)
