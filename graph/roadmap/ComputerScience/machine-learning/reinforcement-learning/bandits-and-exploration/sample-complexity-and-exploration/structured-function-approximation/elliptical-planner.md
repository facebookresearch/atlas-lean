# Elliptical planner

The elliptical planner searches a known low-rank model for policies whose features at a fixed step point in directions not yet covered, until no policy can reach an uncovered direction.

**Input.** A model $\tilde M = (\phi_{0:\tilde h}, \mu_{0:\tilde h})$ of a [low-rank MDP](low-rank-mdp.md) with embedding dimension $d$ and measurable embeddings, in which each $\langle \phi_h(x,a), \mu_h(\cdot) \rangle$ is a transition density, and a threshold $\beta > 0$. Expectations $\mathbb{E}[\,\cdot \mid \pi, \tilde M]$ are over the states and actions observed when policy $\pi$ runs in $\tilde M$, and $\phi_{\tilde h}$ abbreviates $\phi_{\tilde h}(x_{\tilde h}, a_{\tilde h})$.

**Procedure.** Set $\Sigma_0 = I_{d \times d}$. For $t = 1, 2, \dots$:

1. Compute a policy $\pi_t \in \arg\max_\pi \mathbb{E}\big[\phi_{\tilde h}^{\mathsf T} \Sigma_{t-1}^{-1} \phi_{\tilde h} \mid \pi, \tilde M\big]$, the maximum taken over all measurable policies.
2. If this maximum is at most $\beta$, halt and output the uniform mixture $\rho$ of $\pi_1, \dots, \pi_{t-1}$, or $\pi_1$ if $t = 1$, when that mixture would be empty. A mixture policy is executed by drawing one component at the start of the episode and following it throughout.
3. Otherwise set $\Sigma_{\pi_t} = \mathbb{E}\big[\phi_{\tilde h} \phi_{\tilde h}^{\mathsf T} \mid \pi_t, \tilde M\big]$ and $\Sigma_t = \Sigma_{t-1} + \Sigma_{\pi_t}$.

The planner uses only the model, not the environment. The maximum in step 1 is taken exactly here; carrying it out approximately with samples from the model is a separate matter.

## Depends on

- [Low-rank MDP](low-rank-mdp.md)

## Proof depends on

None.

## Sources

- A. Agarwal, S. Kakade, A. Krishnamurthy and W. Sun, "FLAMBE: Structural Complexity and Representation Learning of Low Rank MDPs", Advances in Neural Information Processing Systems 33 (NeurIPS 2020). Numbers from the authors' version arXiv:2006.10814v2: Algorithm 2 and the description of Section 5.1. <https://arxiv.org/abs/2006.10814v2>
