# Central limit theorem for spike times

A spike is the first time the neuron's state crosses a threshold surface. For a neuron model with $N$ stochastic ion channels, this page concerns how this spike time fluctuates around the spike time of the deterministic model $(D)$, scaled by $\sqrt N$: the jitter of spike timing due to finite channel numbers.

**Model $(S_N)$.** A membrane potential $V_N \in \mathbb{R}^p$ evolves by $\dot V_N = f(V_N, \mathbf{e}_N)$ between jumps, where $\mathbf{e}_N = (e_N^{(1)}, \dots, e_N^{(q)})$ collects the proportions of $N$ independent ion channels of each of $q$ types in their $r_j$ conformational states: $e_N^{(j)}$ is a jump Markov process on $\{x \in \{0, \frac1N, \dots, 1\}^{r_j} : \sum_k x_k = 1\}$ in which each channel moves from state $i$ to $k$ at voltage-dependent rate $\alpha^{(j)}_{i,k}(X_N)$ (so the proportions jump by $\pm\frac1N$ at total rate of order $N$), where $X_N = (V_N, \mathbf{e}_N)$ is the stochastic model. The *deterministic model* $(D)$, with solution $X = (v, \mathbf{g})$ and $\mathbf{g} = (\mathbf{g}^{(1)}, \dots, \mathbf{g}^{(q)})$, is

$$\dot v = f(v, \mathbf{g}), \qquad \dot g^{(j)}_k = \sum_{i \ne k}\big(\alpha^{(j)}_{i,k}(X)g^{(j)}_i - \alpha^{(j)}_{k,i}(X)g^{(j)}_k\big),$$

where $g^{(j)}_k$ is the $k$-th component of $\mathbf{g}^{(j)}$. We write this as $\dot X = F(X)$, where $F(x) = (f(x), b(x))$ for $x = (V, \mathbf{e})$ and $b^{(j)}_k(x) = \sum_{i \ne k}\big(\alpha^{(j)}_{i,k}(x)\mathbf{e}^{(j)}_i - \alpha^{(j)}_{k,i}(x)\mathbf{e}^{(j)}_k\big)$. Here $T > 0$ is a fixed time horizon.

**Threshold and fluctuation limit.** Let $\phi : \mathbb{R}^{p+d} \to \mathbb{R}$ be continuously differentiable, with $d = r_1 + \dots + r_q$. The spike times through the threshold surface $\{\phi = 0\}$ are the hitting times $\tau = \inf\{t \ge 0 : \phi(X(t)) \le 0\}$ for the deterministic model and $\tau_N = \inf\{t \ge 0 : \phi(X_N(t)) \le 0\}$ for the stochastic model. Let $Z$ be the limit in law of $Z_N = \sqrt{N}(X_N - X)$. It is the Gaussian process of [Central limit theorem for hybrid neuron models](central-limit-theorem-for-hybrid-neuron-models.md).

**Theorem.** Assume $f$ and the $\alpha$'s are $C^1$, the solution of $(D)$ is bounded on $[0,T]$, $V_N$ is bounded uniformly in $N$ on $[0,T]$, and $X_N(0) = X(0) = X_0$. If $\phi(X(0)) > 0$ and the deterministic trajectory reaches the threshold surface $\{\phi = 0\}$ transversally at time $\tau$ ($\nabla\phi\cdot F < 0$ there) and $\tau_N$ is the corresponding hitting time of $X_N$, then

$$\sqrt{N}(\tau_N - \tau) \Rightarrow -\frac{\nabla\phi(X(\tau))\cdot Z(\tau)}{\nabla\phi(X(\tau))\cdot F(X(\tau))}.$$

## Depends on

- [Central limit theorem for hybrid neuron models](central-limit-theorem-for-hybrid-neuron-models.md)

## Proof depends on

- [Hybrid neuron fluid limit with exponential speed](hybrid-neuron-fluid-limit-with-exponential-speed.md)
- [Central limit theorem for hybrid neuron models](central-limit-theorem-for-hybrid-neuron-models.md)

## Expansion

This page is not ready: its statement rests on K. Pakdaman, M. Thieullen and G. Wainrib (arXiv:1001.2474), and the model, the threshold set-up for $\phi$, and the theorem with its hypotheses have not yet been compared with that work. A good expansion compares each of them with the cited version at the cited locators (Section 2.1 (model), Section 2.4, Theorem 2.5), keeps what the source states, corrects or removes what it does not, and records the version and locators used.

## Sources

- K. Pakdaman, M. Thieullen and G. Wainrib, "Fluid limit theorems for stochastic hybrid systems with application to neuron models", *Advances in Applied Probability* 42 (2010), 761–794, <https://doi.org/10.1239/aap/1282924062>. Preprint version: arXiv:1001.2474 (2010), Section 2.1 (model), Section 2.4, Theorem 2.5, <https://doi.org/10.48550/arXiv.1001.2474>.
