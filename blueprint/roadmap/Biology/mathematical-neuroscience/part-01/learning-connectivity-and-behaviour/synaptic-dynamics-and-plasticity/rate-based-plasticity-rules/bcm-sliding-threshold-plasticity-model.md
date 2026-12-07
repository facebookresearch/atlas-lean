# Bienenstock–Cooper–Munro (BCM) sliding-threshold plasticity model

The Bienenstock–Cooper–Munro rule stabilizes Hebbian synaptic plasticity without an explicit norm constraint by introducing a sliding potentiation–depression threshold that grows superlinearly with average postsynaptic activity.

**Definition (Bienenstock, Cooper and Munro, Section II, eqs. 5 and 7).** "In our threshold modification scheme, the change of the $j$th synapse's strength is written as a product of two terms, the presynaptic activity, $d_j(t)$, and a function, $\phi(c(t), \bar c(t))$, of the postsynaptic variables, the output, $c(t)$, and the average output, $\bar c(t)$." "Neglecting the uniform decay term, for the moment ($\epsilon = 0$), in vector notation, we have $\dot m(t) = \phi(c(t), \bar c(t))\, d(t)$ (5)." "The final requirement on $\phi(c, \bar c)$ thus reads: $\operatorname{sign} \phi(c, \bar c) = \operatorname{sign}(c - \dots)$ for $c > 0$, $\phi(0, \bar c) = 0$ for all $\bar c$ (7) where $c_0$ and $p$ are two fixed positive constants", with the threshold $\theta_M(\bar c) = (\bar c/c_0)^p\bar c$ (Bienenstock, Cooper and Munro, Figure 2 caption).

The page assumes the quadratic modification function $\phi(v, \theta_M) = v(v - \theta_M)$ of the linear response $v = w^\top u$ of a synaptic weight vector $w \in \mathbb{R}^n$ to an $\mathbb{R}^n$-valued random input pattern $u$ with finite fourth moments, with weights and threshold following the averaged dynamical system on $\mathbb{R}^n \times (0, \infty)$

$$
\tau_w \frac{dw}{dt} = \mathbb{E}\bigl[\phi(w^\top u, \theta_M)\, u\bigr], \qquad \tau_\theta \frac{d\theta_M}{dt} = -\theta_M + \frac{\mathbb{E}[(w^\top u)^2]}{v_0},
$$

for a weight time constant $\tau_w > 0$, a threshold time constant $\tau_\theta > 0$ and a target activity scale $v_0 > 0$.

## Depends on

None.

## Proof depends on

None.

## Sources

- E. L. Bienenstock, L. N. Cooper, and P. W. Munro, "Theory for the development of neuron selectivity: orientation specificity and binocular interaction in visual cortex," *Journal of Neuroscience* 2(1) (1982), 32–48. <https://doi.org/10.1523/JNEUROSCI.02-01-00032.1982>. Section II ("Modification of Cortical Synapses"): eqs. 4–7 and Figure 2.
- N. Intrator and L. N. Cooper, "Objective function formulation of the BCM theory of visual cortical plasticity: statistical connections, stability conditions," *Neural Networks* 5(1) (1992), 3–17. <https://doi.org/10.1016/S0893-6080(05)80003-6>. Section 4: the threshold $\Theta_M = E[(x \cdot m)^2]$, the function $\phi(c, \Theta_M) = c^2 - c\Theta_M$ and eq. 3.
