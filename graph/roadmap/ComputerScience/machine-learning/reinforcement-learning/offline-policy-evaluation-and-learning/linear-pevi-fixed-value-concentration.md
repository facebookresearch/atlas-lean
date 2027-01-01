# Concentration of the Bellman residual for a fixed value function

Let $\mathcal D$ contain $K\ge1$ trajectories of an episodic MDP with horizon $H\ge1$, measurable state and action spaces $S,A$ and data law $\mathbb P_{\mathcal D}$. For each stage $h$, the process specifies a probability kernel $J_h$ from $S\times A$ to $[0,1]\times S$ for the joint law of the reward and next state. The Bellman backup of a bounded measurable function $V$ on $S$ is

$$
(\mathbb B_hV)(x,a)=\int_{[0,1]\times S}(r+V(x'))\,J_h(dr,dx'\mid x,a).
$$

Write $(x_h^\tau,a_h^\tau,r_h^\tau,x_{h+1}^\tau)$ for the state, action, reward and next state in trajectory $\tau$ at stage $h$. Assume compliance (Assumption 2.2): for each $h$ and $\tau$, given the current pair $(x_h^\tau,a_h^\tau)$ and all records $(x_h^j,a_h^j,r_h^j,x_{h+1}^j)$ at that same stage with $j<\tau$, the conditional law of $(r_h^\tau,x_{h+1}^\tau)$ is $J_h(\cdot\mid x_h^\tau,a_h^\tau)$ almost surely. Neither independence across trajectories nor conditional independence of reward and next state is assumed.

Fix a stage $h\in\{1,\ldots,H\}$, a deterministic measurable function $V:S\to[0,H-1]$, and $\lambda>0$. For a measurable feature map $\phi:S\times A\to\mathbb R^d$ with $\|\phi(x,a)\|_2\le 1$ for every pair, write $u_h^\tau=\phi(x_h^\tau,a_h^\tau)$ and put

$$
\begin{aligned}
\Lambda_h&=\lambda I_d+\sum_{\tau=1}^K u_h^\tau(u_h^\tau)^\top,\\
Z_h(V)&=\sum_{\tau=1}^K u_h^\tau\bigl(r_h^\tau+V(x_{h+1}^\tau)-(\mathbb B_hV)(x_h^\tau,a_h^\tau)\bigr).
\end{aligned}
$$

Here $I_d$ is the identity, $\mathbb B_h$ is the true Bellman operator, and $\|z\|_M^2=z^\top Mz$. For every $0<\delta<1$,

$$
\mathbb P_{\mathcal D}\!\left(\|Z_h(V)\|_{\Lambda_h^{-1}}^2>
H^2\left(2\log(1/\delta)+d\log(1+K/\lambda)\right)\right)\le\delta,
$$

where $\log$ denotes the natural logarithm.

## Depends on

- [Pessimistic value iteration](pessimistic-value-iteration.md)

## Proof depends on

- [Conditional Hoeffding lemma for symmetric bounds](../../../../Probability/concentration-inequalities/azuma-s-inequality/cond-exp-exp-mul-le-of-abs-le.md)
- [Self-normalized bound for vector-valued martingales](../bandits-and-exploration/sample-complexity-and-exploration/structured-function-approximation/self-normalized-bound-for-vector-martingales.md)
- [Monotonicity of the determinant for real positive semidefinite matrices: $\det S \le \det D$ when $S \succeq 0$ and $D - S \succeq 0$](../../../../LinearAlgebra/positive-definite-matrices/determinant-inequalities/fischer-s-determinant-inequality/det-le-det-of-pos-semidef-le.md)

## Sources

- Y. Jin, Z. Yang and Z. Wang, [*Is Pessimism Provably Efficient for Offline RL?*](https://proceedings.mlr.press/v139/jin21e/jin21e.pdf), ICML 2021, PMLR 139, §2.1, (2.4), §2.2, Definition 2.1, (2.7) and Assumption 2.2, Definition 4.3 and (4.6); [supplement](https://proceedings.mlr.press/v139/jin21e/jin21e-supp.pdf), §E.2, (E.7) and Lemma E.2. See also [arXiv:2012.15085v3](https://arxiv.org/abs/2012.15085v3), Appendix B.2, Lemma B.2, and Appendix E, Lemma E.2.
- Y. Abbasi-Yadkori, D. Pál and C. Szepesvári, [*Improved Algorithms for Linear Stochastic Bandits*](https://proceedings.neurips.cc/paper_files/paper/2011/file/e1d5be1c7f2f456670de3d53c7b54f4a-Paper.pdf), NIPS 2011, Theorem 1 (the self-normalized inequality used in the proof).
