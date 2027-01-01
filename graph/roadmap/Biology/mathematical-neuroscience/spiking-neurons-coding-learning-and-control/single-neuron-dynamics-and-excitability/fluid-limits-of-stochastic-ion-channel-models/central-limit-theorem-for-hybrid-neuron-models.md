# Central limit theorem for hybrid neuron models

For a neuron model with $N$ stochastic ion channels coupled to its membrane potential, this page concerns the fluctuations of the whole state, voltage and channel proportions, around the deterministic model $(D)$, scaled by $\sqrt N$, and their limit in law as $N \to \infty$.

**Model $(S_N)$.** A membrane potential $V_N \in \mathbb{R}^p$ evolves by $\dot V_N = f(V_N, \mathbf{e}_N)$ between jumps, where $\mathbf{e}_N = (e_N^{(1)}, \dots, e_N^{(q)})$ collects the proportions of $N$ independent ion channels of each of $q$ types in their $r_j$ conformational states: $e_N^{(j)}$ is a jump Markov process on $\{x \in \{0, \frac1N, \dots, 1\}^{r_j} : \sum_k x_k = 1\}$ in which each channel moves from state $i$ to $k$ at voltage-dependent rate $\alpha^{(j)}_{i,k}(X_N)$ (so the proportions jump by $\pm\frac1N$ at total rate of order $N$), where $X_N = (V_N, \mathbf{e}_N)$ is the stochastic model. The *deterministic model* $(D)$, with solution $X = (v, \mathbf{g})$ and $\mathbf{g} = (\mathbf{g}^{(1)}, \dots, \mathbf{g}^{(q)})$, is

$$\dot v = f(v, \mathbf{g}), \qquad \dot g^{(j)}_k = \sum_{i \ne k}\big(\alpha^{(j)}_{i,k}(X)g^{(j)}_i - \alpha^{(j)}_{k,i}(X)g^{(j)}_k\big),$$

where $g^{(j)}_k$ is the $k$-th component of $\mathbf{g}^{(j)}$. Here $T > 0$ is a fixed time horizon.

**Linearisation and noise.** For $x = (V, \mathbf{e}) \in \mathbb{R}^p \times \mathbb{R}^d$, $d = r_1 + \dots + r_q$, the channel drift is $b = (b^{(1)}, \dots, b^{(q)})$ with $b^{(j)}_k(x) = \sum_{i \ne k}\big(\alpha^{(j)}_{i,k}(x)\mathbf{e}^{(j)}_i - \alpha^{(j)}_{k,i}(x)\mathbf{e}^{(j)}_k\big)$. The vector field of $(D)$ is $F(x) = (f(x), b(x))$, so that $\dot X = F(X)$, and $DF$ is its Jacobian matrix. Let $u^{(j)}_k$ be the $k$-th unit vector of $\mathbb{R}^{r_j}$ and $u^{(j)}_{l,k} = u^{(j)}_l - u^{(j)}_k$, so that $\mathbf{e}^{(j)}_N$ changes by $\frac1N u^{(j)}_{l,k}$ when one channel moves from state $k$ to state $l$. The channel-transition covariance is

$$G^{(j)}(x) = \sum_{k \ne l} \mathbf{e}^{(j)}_k\,\alpha^{(j)}_{k,l}(x)\, u^{(j)}_{l,k}\big(u^{(j)}_{l,k}\big)^{\mathsf T},$$

and $\sigma^{(j)}(x)$ is a square root of it, $\sigma^{(j)}\sigma^{(j)\mathsf T} = G^{(j)}$. Let $W = (W^1, \dots, W^q)$, where the $W^j$ are independent standard $r_j$-dimensional Brownian motions. The noise term $(0, \sigma(X(t))\,dW)$ is zero in the voltage block and has $j$-th channel block $\sigma^{(j)}(X(t))\,dW^j$.

**Theorem.** Assume $f$ and the $\alpha$'s are $C^1$, the solution of $(D)$ is bounded on $[0,T]$, $V_N$ is bounded uniformly in $N$ on $[0,T]$, and the stochastic model $X_N = (V_N, \mathbf{e}_N)$ and the deterministic model $X = (v, \mathbf{g})$ have identical initial conditions $X_N(0) = X(0) = X_0$. Then $Z_N = \sqrt{N}(X_N - X)$ converges in law to the Gaussian process $Z$ solving the linearised equation $dZ = DF(X(t))Z\,dt + (0, \sigma(X(t))\,dW)$ (equivalently, an explicit equation for its characteristic function).

## Depends on

The statement uses standard multidimensional Brownian motion, Itô integrals of matrix-valued integrands and convergence in law of processes, which have no page yet.

## Proof depends on

- [Hybrid neuron fluid limit with exponential speed](hybrid-neuron-fluid-limit-with-exponential-speed.md)

## Expansion

This page is not ready: its statement rests on K. Pakdaman, M. Thieullen and G. Wainrib (arXiv:1001.2474), and the models $(S_N)$ and $(D)$, the channel drift $b$, the covariance $G^{(j)}$ and its square root, the norms, and the theorem with its hypotheses have not yet been compared with that work. A good expansion compares each of them with the cited version at the cited locators (Section 2.1 (model), Section 2.4, Theorems 2.3 and 2.4), keeps what the source states, corrects or removes what it does not, and records the version and locators used.

## Sources

- K. Pakdaman, M. Thieullen and G. Wainrib, "Fluid limit theorems for stochastic hybrid systems with application to neuron models", *Advances in Applied Probability* 42 (2010), 761–794, <https://doi.org/10.1239/aap/1282924062>. Preprint version: arXiv:1001.2474 (2010), Section 2.1 (model), Section 2.4, Theorems 2.3 and 2.4, <https://doi.org/10.48550/arXiv.1001.2474>.
