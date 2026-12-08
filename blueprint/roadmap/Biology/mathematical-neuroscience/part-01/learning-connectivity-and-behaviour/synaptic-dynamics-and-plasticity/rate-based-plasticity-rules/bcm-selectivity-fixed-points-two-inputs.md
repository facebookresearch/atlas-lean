# Selectivity fixed points of the adiabatic two-input BCM rule

For two orthonormal input patterns presented with positive probabilities, the adiabatic quadratic BCM dynamics has unstable zero and non-selective equilibria and two locally asymptotically stable maximally selective fixed points.

**Theorem.** Consider the adiabatic quadratic BCM rule ($v_0 > 0$, $\tau_w > 0$, $\theta_M = \mathbb{E}[v^2]/v_0$) driven by two orthonormal input vectors $u^{(1)}, u^{(2)} \in \mathbb{R}^2$ presented with probabilities $p_1, p_2 > 0$, $p_1 + p_2 = 1$. The presentation law is a probability measure on the standard measurable two-point space, with singleton masses $p_1$ and $p_2$. In response coordinates $v_k = w^\top u^{(k)}$ ($k = 1, 2$), the system reads

$$
\tau_w \dot{v}_k = p_k v_k\bigl(v_k - \theta_M(v)\bigr), \qquad \theta_M(v) = \frac{p_1 v_1^2 + p_2 v_2^2}{v_0}.
$$

The quasi-steady threshold of the averaged weight model equals $\theta_M(v)$, and applying the response-coordinate map to its adiabatic weight field gives this response field $F$. For every $T>0$, a weight curve solving the adiabatic weight equation on $[0,T)$ maps to a response curve solving the displayed response equation on $[0,T)$, with derivatives taken within that interval.

The response field is differentiable everywhere, with Jacobian
$$
J_{jk}(v)=
\frac{\delta_{jk}p_j(2v_j-\theta_M(v))}{\tau_w}
-\frac{2p_jp_kv_jv_k}{\tau_w v_0}.
$$

All norms below are the maximum norm. A forward solution from $a$ is a curve $x:\mathbb R\to\mathbb R^2$ with $x(0)=a$ satisfying $\dot x(t)=F(x(t))$ on $[0,\infty)$, using a derivative within this interval at zero. Local asymptotic stability is asserted in the full real response space: there is $r>0$ such that every initial state within distance $r$ has a forward solution and every such solution converges to the equilibrium; furthermore, for every $\varepsilon>0$ there is $\delta>0$ such that every forward solution starting within distance $\delta$ stays within distance $\varepsilon$ for all $t\ge0$.

Within the nonnegative orthant $v_1, v_2 \ge 0$, the system has exactly four equilibria:

1. the trivial equilibrium $(0,0)$, with zero Jacobian and zero linearization. Its quadratic directional drift is positive in every strictly positive direction: for every $a_1,a_2>0$ and $k=1,2$,
   $$
   \lim_{c\to0^+}\frac{F_k(ca)}{c^2}
   =\frac{p_k a_k^2}{\tau_w}>0.
   $$
   It is also nonlinearly unstable to every sufficiently small strictly positive initial response: there exists $\varepsilon>0$ such that every $a$ with $a_1,a_2>0$ and $\|a\|_\infty<\varepsilon$ has a forward solution, and every such solution reaches $\|x(t)\|_\infty\ge\varepsilon$ at some $t\ge0$;
2. the non-selective equilibrium $(v_0,v_0)$ with $\theta_M=v_0$, which is a saddle with one negative and one strictly positive eigenvalue. Its Jacobian is
   $$
   J=
   \frac{v_0}{\tau_w}
   \begin{pmatrix}
   p_1(1-2p_1)&-2p_1p_2\\
   -2p_1p_2&p_2(1-2p_2)
   \end{pmatrix},
   \qquad
   \det J=-\frac{p_1p_2v_0^2}{\tau_w^2}<0.
   $$
   Its complex spectrum consists exactly of two real numbers $\lambda_-<0<\lambda_+$. It is dynamically unstable from nonnegative initial responses: there exists $\varepsilon>0$ such that for every $\delta>0$ there are a nonnegative initial response $a$ within distance $\delta$, a forward solution from $a$, and a time $t\ge0$ at which the distance from $(v_0,v_0)$ is at least $\varepsilon$;
3. the two maximally selective equilibria $(v_0/p_1,0)$ and $(0,v_0/p_2)$, with thresholds $v_0/p_1$ and $v_0/p_2$, respectively. Each is locally asymptotically stable with strictly negative eigenvalues $(-v_0/\tau_w,-(p_2/p_1)v_0/\tau_w)$ and $(-(p_1/p_2)v_0/\tau_w,-v_0/\tau_w)$ respectively. Their Jacobians are diagonal in the displayed response-coordinate order, with these diagonal entries, and their complex spectra contain exactly the displayed values. Repeated eigenvalues are allowed.

## Expansion

Statement prerequisites:

- [Bienenstock–Cooper–Munro (BCM) sliding-threshold plasticity model](bcm-sliding-threshold-plasticity-model.md)

Proof prerequisites:

- [Bienenstock–Cooper–Munro (BCM) sliding-threshold plasticity model](bcm-sliding-threshold-plasticity-model.md)

## Sources

- E. L. Bienenstock, L. N. Cooper, and P. W. Munro, "Theory for the development of neuron selectivity: orientation specificity and binocular interaction in visual cortex," *Journal of Neuroscience* 2(1) (1982), 32–48, §3. <https://doi.org/10.1523/JNEUROSCI.02-01-00032.1982>
- G. C. Castellani, N. Intrator, H. Shouval, and L. N. Cooper, "Solutions of the BCM learning rule in a network of lateral interacting nonlinear neurons," *Network: Computation in Neural Systems* 10(2) (1999), 111–121. <https://doi.org/10.1088/0954-898X_10_2_001>
