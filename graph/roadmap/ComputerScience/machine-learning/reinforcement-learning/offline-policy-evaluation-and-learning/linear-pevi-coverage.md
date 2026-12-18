# Pessimistic value iteration under coverage of an optimal policy

Use $K$ trajectories $\mathcal D$ compliant with the linear MDP of Jin, Yang and Wang, with measurable features. Fix an optimal policy $\pi^*$, and write

$$
\Sigma_h(x)=\mathbb E_{\pi^*}\!\left[\phi(s_h,a_h)\phi(s_h,a_h)^\top\mid s_1=x\right]
$$

for the second moment of the feature at stage $h$ on a trajectory of $\pi^*$ started at $x$ in the true process. For $0<\xi<1$ run the linear ridge updates with $\lambda=1$, $\zeta=\log(4dHK/\xi)$ and $\beta=c\,dH\sqrt\zeta$ for a sufficiently large absolute constant $c$ and natural logarithm.

Assume that for an absolute constant $c^\dagger>0$, with data probability at least $1-\xi/2$,

$$
\Lambda_h\succeq I_d+c^\dagger K\Sigma_h(x)
\quad\text{for every }x\in S,\quad h\in\{1,\ldots,H\},
$$

where $\succeq$ means that the difference is positive semidefinite. Take the events in these probability statements to be measurable. With probability at least $1-\xi$ over the data,

$$
\mathrm{SubOpt}(\mathrm{Pess}(\mathcal D);x)
\le c' d^{3/2}H^2 K^{-1/2}\sqrt\zeta\quad\text{for every }x\in S,
$$

where $c'>0$ depends only on $c^\dagger$ and $c$. If a fixed $r$ bounds $\operatorname{rank}\Sigma_h(x)$ for every $h,x$, then with data probability at least $1-\xi$,

$$
\mathrm{SubOpt}(\mathrm{Pess}(\mathcal D);x)
\le c'' dH^2 K^{-1/2}\sqrt\zeta\quad\text{for every }x\in S,
$$

where $c''>0$ depends only on $c^\dagger,c,r$. Suboptimality is the loss in expected total reward relative to $\pi^*$ from the same initial state.

## Depends on

- [Linear MDP with an integral bound on the transition measures](linear-mdp-for-offline-learning.md)
- [Pessimistic value iteration](pessimistic-value-iteration.md)
- [Ridge updates for pessimistic value iteration in linear MDPs](linear-pevi-algorithm.md)

## Proof depends on

- [Suboptimality of pessimistic value iteration in linear MDPs](linear-pevi-suboptimality.md)
- [Cauchy–Schwarz inequality in an inner product space](../../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md)

## Sources

- Y. Jin, Z. Yang and Z. Wang, [*Is Pessimism Provably Efficient for Offline RL?*](https://proceedings.mlr.press/v139/jin21e/jin21e.pdf), ICML 2021, PMLR 139, §4.2, Corollary 4.5, (4.9) to (4.11); [supplement](https://proceedings.mlr.press/v139/jin21e/jin21e-supp.pdf), §E.3. See also [arXiv:2012.15085v3](https://arxiv.org/abs/2012.15085v3), §4.2, Corollary 4.5.
