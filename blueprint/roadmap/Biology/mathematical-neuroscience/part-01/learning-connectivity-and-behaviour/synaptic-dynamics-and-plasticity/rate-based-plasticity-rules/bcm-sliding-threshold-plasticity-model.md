# Bienenstock–Cooper–Munro (BCM) sliding-threshold plasticity model

The Bienenstock–Cooper–Munro rule couples Hebbian weight change to a sliding potentiation–depression threshold.

**Definition.** Let $u$ be an $\mathbb{R}^n$-valued random input pattern with finite fourth moments, $w \in \mathbb{R}^n$ a synaptic weight vector, and $v = w^\top u$ the linear postsynaptic response. Fix weight time constant $\tau_w > 0$, threshold time constant $\tau_\theta > 0$, and target activity scale $v_0 > 0$. The *quadratic BCM modification function* is

$$
\phi(v, \theta_M) = v(v - \theta_M),
$$

which vanishes at $v = 0$ and $v = \theta_M$, is negative (LTD) on $(0, \theta_M)$, and is positive (LTP) on $(\theta_M, \infty)$ whenever $\theta_M > 0$. The *averaged quadratic BCM dynamical system* on $\mathbb{R}^n \times (0, \infty)$ is

$$
\tau_w \frac{dw}{dt} = \mathbb{E}\bigl[\phi(w^\top u, \theta_M)\, u\bigr], \qquad \tau_\theta \frac{d\theta_M}{dt} = -\theta_M + \frac{\mathbb{E}[(w^\top u)^2]}{v_0}.
$$

Both expectations exist for every $w$ and $\theta_M$. Because $\mathbb{E}[(w^\top u)^2] \ge 0$, a solution on $[0, T)$ that starts with $\theta_M(0) > 0$ keeps $\theta_M(t) > 0$ for every $t \in [0, T)$. For each fixed $w$, the threshold drift vanishes exactly at the quasi-steady value $\theta_M(w) = \mathbb{E}[(w^\top u)^2] / v_0 \ge 0$, and scaling $w \mapsto c w$ ($c > 1$) scales $v$ by $c$ and $\theta_M(w)$ by $c^2$.

## Remarks

**The source's version.**

Bienenstock, Cooper and Munro, Section II, eqs. 5 and 7: "In our threshold modification scheme, the change of the jth synapse’s strength is written … a product of two terms, the presynaptic activity, …, and a function, …, of the postsynaptic variables, the output, …, and the average output, …." "Neglecting the uniform decay term, for the moment (…), in vector notation, we have …" "The final requirement on … thus reads: … where … and … are two fixed positive constants". The function is $\phi(c(t), \bar c(t))$ of the output $c(t)$ and the average output $\bar c(t)$, with presynaptic activity $d_j(t)$ (Section II); eq. 5 is $\dot m(t) = \phi(c(t), \bar c(t))\, d(t)$ with $\epsilon = 0$ (Section II, eq. 5); eq. 7 is $\operatorname{sign} \phi(c, \bar c) = \operatorname{sign}(c - \theta_M)$ for $c > 0$ and $\phi(0, \bar c) = 0$ for all $\bar c$ (Section II, eq. 7), with the threshold $\theta_M(\bar c) = (\bar c/c_0)^p\bar c$ (Bienenstock, Cooper and Munro, Figure 2 caption).

Bienenstock, Cooper and Munro (1982, section II) make the modification threshold a nonlinear function of the time-averaged output and state that using this average "is necessary in order to allow both boundedness of the state and efficient threshold modification".

## Sources

- E. L. Bienenstock, L. N. Cooper, and P. W. Munro, "Theory for the development of neuron selectivity: orientation specificity and binocular interaction in visual cortex," *Journal of Neuroscience* 2(1) (1982), 32–48. <https://doi.org/10.1523/JNEUROSCI.02-01-00032.1982>. Section II ("Modification of Cortical Synapses"): eqs. 4–7 and Figure 2.
- N. Intrator and L. N. Cooper, "Objective function formulation of the BCM theory of visual cortical plasticity: statistical connections, stability conditions," *Neural Networks* 5(1) (1992), 3–17. <https://doi.org/10.1016/S0893-6080(05)80003-6>. Section 4: the threshold $\Theta_M = E[(x \cdot m)^2]$, the function $\phi(c, \Theta_M) = c^2 - c\Theta_M$ and eq. 3.
