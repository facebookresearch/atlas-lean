# Panetta's theorem on tumour recurrence under periodically pulsed chemotherapy in a competitive environment

Under pulsed chemotherapy in a Lotka–Volterra competition model of normal and tumour cells, the tumour-free periodic solution is locally asymptotically stable when an explicit log-multiplier, affine in the dosing period, is negative and unstable when it is positive; a critical period exists only if this affine function has an admissible root.

Let $r_1, b_1, c_1, r_2, b_2, c_2 > 0$ and $\delta_1, \delta_2 \in (0, 1)$. Between doses $\dot N = N(r_1 - b_1N - c_1T)$, $\dot T = T(r_2 - b_2T - c_2N)$, and at $t = k\tau$, $k \in \mathbb{N}$, $N(k\tau^+) = (1 - \delta_1)N(k\tau)$, $T(k\tau^+) = (1 - \delta_2)T(k\tau)$. Let $\tau_0 = -\ln(1 - \delta_1)/r_1$ and assume $\tau > \tau_0$; then the tumour-free system has a unique positive $\tau$-periodic solution $N^*$, and integrating $\dot N^*/N^*$ over a period gives $b_1\int_0^\tau N^*\,dt = r_1\tau + \ln(1 - \delta_1)$. Set $\sigma = r_2 - c_2r_1/b_1$ and $\kappa = -(c_2/b_1)\ln(1 - \delta_1) + \ln(1 - \delta_2)$.

**Theorem (Panetta 1996).** Under the hypotheses above, with $\Lambda(\tau) = \int_0^\tau (r_2 - c_2N^*)\,dt + \ln(1 - \delta_2) = \sigma\tau + \kappa$,

$$
\Lambda(\tau) < 0 \ \Longrightarrow\ (N^*, 0) \text{ locally asymptotically stable}, \qquad \Lambda(\tau) > 0 \ \Longrightarrow\ (N^*, 0) \text{ unstable} .
$$

The stroboscopic map at $(N^*, 0)$ has the triangular linearization with multipliers $e^{\Lambda(\tau)}$ and $e^{-(r_1\tau + \ln(1 - \delta_1))} < 1$; $\Lambda(\tau) = 0$ is nonhyperbolic and not covered. If $\sigma \ne 0$ and $\tau^* = -\kappa/\sigma > \tau_0$, then $\tau^*$ is a simple critical period: for $\sigma > 0$ the tumour-free solution is stable for $\tau \in (\tau_0, \tau^*)$ and unstable for $\tau > \tau^*$, while for $\sigma < 0$ it is unstable for $\tau \in (\tau_0, \tau^*)$ and stable for $\tau > \tau^*$. If $\sigma = 0$, or $\tau^* \le \tau_0$, the sign of $\Lambda$ does not change on $(\tau_0, \infty)$. The statement is local and gives no global cure or recurrence dichotomy.

## Depends on

None.

## Proof depends on

- [The periodic solution solves the impulsive equation](../../../../Analysis/ordinary-differential-equations/linear-systems-and-fundamental-matrices/is-solution-periodic-solution.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Impulsive competition system and the positive periodic solution of the tumour-free logistic equation with pulses
2. Stroboscopic map and its triangular linearization at the tumour-free periodic orbit
3. Affine log-multiplier and the two orientations of a simple critical dosing period

## Sources

- [J. C. Panetta, *A mathematical model of periodically pulsed chemotherapy: Tumor recurrence and metastasis in a competitive environment*, Bull. Math. Biol. 58 (1996), 425-447](https://doi.org/10.1007/bf02460591)
