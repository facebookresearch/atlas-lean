# FLAMBE

FLAMBE (Feature Learning And Model-Based Exploration) is the reward-free algorithm that alternates maximum-likelihood fitting of a low-rank model with model-based planning of exploratory policies.

**Setting.** $M$ is a [low-rank MDP](low-rank-mdp.md) of dimension $d$ and horizon $H$ with $K$ actions, and $\Phi \subset \{\mathcal X \times \mathcal A \to \mathbb{R}^d\}$ and $\Upsilon \subset \{\mathcal X \to \mathbb{R}^d\}$ are finite nonempty classes of measurable candidate embeddings. For each pair $(\phi, \mu) \in \Phi \times \Upsilon$ and each $(x,a)$, $\langle \phi(x,a), \mu(\cdot) \rangle$ is assumed to be a measurable transition density, nonnegative with integral $1$, as both oracles presuppose, and every candidate pair satisfies the low-rank normalization, in particular $\lVert\phi(x,a)\rVert \le 1$.

**Oracles (Definition 3).** The maximum-likelihood oracle MLE takes a dataset $D$ of triples $(x, a, x')$ and returns $\arg\max_{\phi \in \Phi, \mu \in \Upsilon} \sum_{(x,a,x') \in D} \log \langle \phi(x,a), \mu(x') \rangle$. The sampling oracle SAMP takes $(\phi, \mu) \in \Phi \times \Upsilon$ and $(x, a)$ and returns a sample $x' \sim \langle \phi(x,a), \mu(\cdot) \rangle$; repeated calls give independent samples.

**Procedure (Algorithm 1).** Inputs are parameters $\beta > 0$, $n \ge 1$ and $J_{\max} \ge 1$. Set $\rho_0$ to the policy that takes all actions uniformly at random, and $D_h = \emptyset$ for each $h \in \{0, \dots, H-1\}$. For $j = 1, \dots, J_{\max}$:

1. For $h = 0, \dots, H-1$: collect $n$ triples $(x_h, a_h, x_{h+1})$ by rolling in to $x_h$ with $\rho_{j-1}$ and taking $a_h$ uniformly at random; add them to $D_h$; set $(\hat\phi_h, \hat\mu_h) \gets \mathrm{MLE}(D_h)$ and $\hat T_h(x_{h+1} \mid x_h, a_h) = \langle \hat\phi_h(x_h, a_h), \hat\mu_h(x_{h+1}) \rangle$.
2. For each $h \in \{1, \dots, H-1\}$, run the [elliptical planner](elliptical-planner.md) with threshold $\beta$ on the learned $h$-step model $\hat T_{0:h-1}$, with quadratic forms in $\hat\phi_{h-1}$, to obtain a mixture policy $\rho^{\mathrm{pre}}_h$. For $h = 0$ the prefix $\rho^{\mathrm{pre}}_0$ is empty. The planner page states the ideal optimization step; the algorithm carries it out approximately with SAMP.
3. Let $\rho_j$ be the uniform mixture over $h \in \{0, \dots, H-1\}$ of the policies that follow $\rho^{\mathrm{pre}}_h$ for the first $h$ steps and then act uniformly at random.

After $J_{\max}$ iterations, output the current model $\hat M = (\hat\phi_{0:H-1}, \hat\mu_{0:H-1})$.

## Depends on

- [Low-rank MDP](low-rank-mdp.md)
- [Elliptical planner](elliptical-planner.md)

## Proof depends on

None.

## Sources

- A. Agarwal, S. Kakade, A. Krishnamurthy and W. Sun, "FLAMBE: Structural Complexity and Representation Learning of Low Rank MDPs", Advances in Neural Information Processing Systems 33 (NeurIPS 2020). Numbers from the authors' version arXiv:2006.10814v2: Definition 3 (oracles), Section 5.1 and Algorithm 1. <https://arxiv.org/abs/2006.10814v2>
