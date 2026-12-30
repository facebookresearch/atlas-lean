# Hybrid neuron fluid limit with exponential speed

How close does a neuron model with $N$ stochastic ion channels stay to its deterministic limit? This page concerns the law of large numbers for the stochastic hybrid model $(S_N)$ as $N \to \infty$, and how fast the probability of a large distance from the deterministic model $(D)$ decays in $N$.

**Model $(S_N)$.** A membrane potential $V_N \in \mathbb{R}^p$ evolves by $\dot V_N = f(V_N, \mathbf{e}_N)$ between jumps, where $\mathbf{e}_N = (e_N^{(1)}, \dots, e_N^{(q)})$ collects the proportions of $N$ independent ion channels of each of $q$ types in their $r_j$ conformational states: $e_N^{(j)}$ is a jump Markov process on $\{x \in \{0, \frac1N, \dots, 1\}^{r_j} : \sum_k x_k = 1\}$ in which each channel moves from state $i$ to $k$ at voltage-dependent rate $\alpha^{(j)}_{i,k}(X_N)$ (so the proportions jump by $\pm\frac1N$ at total rate of order $N$), where $X_N = (V_N, \mathbf{e}_N)$. We write $e^{(j)}_{N,k}$ for the $k$-th component of $\mathbf{e}^{(j)}_N = e^{(j)}_N$. The *deterministic model* $(D)$, with solution $X = (v, \mathbf{g})$ and $\mathbf{g} = (\mathbf{g}^{(1)}, \dots, \mathbf{g}^{(q)})$, is

$$\dot v = f(v, \mathbf{g}), \qquad \dot g^{(j)}_k = \sum_{i \ne k}\big(\alpha^{(j)}_{i,k}(X)g^{(j)}_i - \alpha^{(j)}_{k,i}(X)g^{(j)}_k\big),$$

where $g^{(j)}_k$ is the $k$-th component of $\mathbf{g}^{(j)}$. An example is the Hodgkin–Huxley equations as the limit of Markov channel models. Here $T > 0$ is a fixed time horizon, and $\|\cdot\|$ is the Euclidean norm.

**Theorem.** Assume $f$ and the $\alpha$'s are $C^1$, the solution of $(D)$ is bounded on $[0,T]$, and $V_N$ is bounded uniformly in $N$ on $[0,T]$. Then for suitable initial data, $\sup_{t\le T}\|V_N - v\|$ and $\sup_{t\le T}|e^{(j)}_{N,k} - g^{(j)}_k|$ converge to $0$ in probability, and for small $\Delta > 0$

$$\limsup_{N\to\infty}\frac1N\log\mathbf{P}\Big[\sup_{t\le T}\Big(\|V_N - v\|^2 + \sum_j\|\mathbf{e}^{(j)}_N - \mathbf{g}^{(j)}\|^2\Big) > \Delta\Big] \le -\frac{\Delta e^{-B(T)T}}{CT}$$

for constants $B(T), C > 0$.

## Depends on

The statement uses a piecewise-deterministic Markov process whose jump rates depend on its continuous component, and convergence in probability, which have no page yet.

## Proof depends on

- [Gronwall inequality (integral form)](../../../../../Analysis/ordinary-differential-equations/existence-and-uniqueness-of-solutions/gronwall-inequality/gronwall-inequality-integral-form.md)

## Expansion

This page is not ready: its statement rests on K. Pakdaman, M. Thieullen and G. Wainrib (arXiv:1001.2474), and the models $(S_N)$ and $(D)$, the norms, and the theorem with its hypotheses have not yet been compared with that work. A good expansion compares each of them with the cited version at the cited locators (Section 2.1 (model), Section 2.2, Theorem 2.1, Section 3.2 (Hodgkin–Huxley example)), keeps what the source states, corrects or removes what it does not, and records the version and locators used.

## Sources

- K. Pakdaman, M. Thieullen and G. Wainrib, "Fluid limit theorems for stochastic hybrid systems with application to neuron models", *Advances in Applied Probability* 42 (2010), 761–794, <https://doi.org/10.1239/aap/1282924062>. Preprint version: arXiv:1001.2474 (2010), Section 2.1 (model), Section 2.2, Theorem 2.1, Section 3.2 (Hodgkin–Huxley example), <https://doi.org/10.48550/arXiv.1001.2474>.
