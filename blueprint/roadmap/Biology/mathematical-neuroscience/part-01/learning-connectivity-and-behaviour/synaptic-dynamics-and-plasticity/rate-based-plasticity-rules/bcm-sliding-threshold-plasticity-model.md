# Bienenstock–Cooper–Munro (BCM) sliding-threshold plasticity model

The Bienenstock–Cooper–Munro rule stabilizes Hebbian synaptic plasticity without an explicit norm constraint by introducing a sliding potentiation–depression threshold that grows superlinearly with average postsynaptic activity.

**Definition.** Let $u$ be an $\mathbb{R}^n$-valued random input pattern with finite fourth moments, $w \in \mathbb{R}^n$ a synaptic weight vector, and $v = w^\top u$ the linear postsynaptic response. Fix weight time constant $\tau_w > 0$, threshold time constant $\tau_\theta > 0$, and target activity scale $v_0 > 0$. The *quadratic BCM modification function* is

$$
\phi(v, \theta_M) = v(v - \theta_M),
$$

which vanishes at $v = 0$ and $v = \theta_M$, is negative (LTD) on $(0, \theta_M)$, and is positive (LTP) on $(\theta_M, \infty)$ whenever $\theta_M > 0$. The *averaged quadratic BCM dynamical system* on $\mathbb{R}^n \times (0, \infty)$ is

$$
\tau_w \frac{dw}{dt} = \mathbb{E}\bigl[\phi(w^\top u, \theta_M)\, u\bigr], \qquad \tau_\theta \frac{d\theta_M}{dt} = -\theta_M + \frac{\mathbb{E}[(w^\top u)^2]}{v_0}.
$$

Because $\mathbb{E}[(w^\top u)^2] \ge 0$, the half-space $\theta_M > 0$ is forward invariant. In the adiabatic limit $\tau_\theta \ll \tau_w$, the sliding threshold tracks its quasi-steady value $\theta_M(w) = \mathbb{E}[(w^\top u)^2] / v_0$, ensuring negative feedback because scaling $w \mapsto c w$ ($c > 1$) scales $v$ by $c$ while raising $\theta_M$ by the factor $c^2$.

## Depends on

- [Linear Hebbian correlation plasticity and unbounded norm growth](hebbian-correlation-plasticity-and-unbounded-growth.md)

## Proof depends on

None.

## Sources

- E. L. Bienenstock, L. N. Cooper, and P. W. Munro, "Theory for the development of neuron selectivity: orientation specificity and binocular interaction in visual cortex," *Journal of Neuroscience* 2(1) (1982), 32–48. <https://doi.org/10.1523/JNEUROSCI.02-01-00032.1982>
- N. Intrator and L. N. Cooper, "Objective function formulation of the BCM theory of visual cortical plasticity: statistical connections, stability conditions," *Neural Networks* 5(1) (1992), 3–17. <https://doi.org/10.1016/S0893-6080(05)80003-6>
