# Optimism of modified Monotonic Value Propagation

Run [modified Monotonic Value Propagation](modified-monotonic-value-propagation.md) with inputs $S$, $A$, $H$, $K$ and $\delta$ on an MDP of its environment, with $\delta' = \delta/(200SAH^2K^2)$, and let $Q^k_h$ and $V^k_h$ be its estimates before episode $k$. For a deterministic Markov policy $\pi$ let $Q_h^\pi(s, a) = \mathbb{E}_\pi\big[\sum_{j=h}^H r_j' \mid (s_h, a_h) = (s, a)\big]$ and $V_h^\pi(s) = \mathbb{E}_\pi\big[\sum_{j=h}^H r_j' \mid s_h = s\big]$, under the random rewards and the transitions, where the process is started at step $h$ in $s$ and, for $Q_h^\pi(s, a)$, made to take the action $a$ there; so these values are defined also for states and pairs that $\pi$ reaches with probability zero, and the total reward from step $h$ on is required to be at most $H$ from every such start. Let $Q^\star_h(s, a) = \max_\pi Q^\pi_h(s, a)$ and $V^\star_h(s) = \max_\pi V^\pi_h(s)$. Then with probability at least $1 - 4SAHK\delta'$,

$$
Q^k_h(s, a) \ge Q^\star_h(s, a) \quad\text{and}\quad V^k_h(s) \ge V^\star_h(s) \qquad\text{for all } (s, a, h, k).
$$

## Expansion

This node states a precise result. A good expansion adds a page for each pending prerequisite below and links it under the dependency sections.

- Proof prerequisite: the monotonicity (63) of the source: for a probability vector $p$ on the states, an integer $n \ge 1$ and vectors $v$ with $0 \le v \le H$ entrywise, $f(p, v, n) = \langle p, v\rangle + \max\{\frac{20}{3}\sqrt{\mathbb{V}(p, v)\log(1/\delta')/n},\ \frac{400}{9} H\log(1/\delta')/n\}$ is non-decreasing in each entry of $v$.

## Depends on

- [Modified Monotonic Value Propagation](modified-monotonic-value-propagation.md)
- [Episodic Markov decision process with stage-dependent transitions](episodic-mdp-with-stage-dependent-transitions.md)

## Proof depends on

- [Empirical Bernstein inequality of Maurer and Pontil](../../../../../Probability/concentration-inequalities/sub-exponential-variables-and-bernstein-s-inequa/maurer-pontil-bound-for-the-empirical-mean.md), for a variable $Z$ with values in $[0,1]$ and for $1-Z$; a union bound gives the two-sided form that the source uses as its Lemma 19 in the proofs of its Lemmas 8 and 10, with probability at least $1-2\delta$

## Sources

- Z. Zhang, Y. Chen, J. D. Lee and S. S. Du, "Settling the Sample Complexity of Online Reinforcement Learning", *Journal of the ACM* (2025), doi:10.1145/3733592, read in the accepted version arXiv:2307.13586v4, numbering of v4, Lemma 8 and its proof (Appendix C.1, with the claim (63)), the values (14) and (15), and Lemma 19 (Appendix A). [arXiv](https://arxiv.org/abs/2307.13586v4)
- A. Maurer and M. Pontil, "Empirical Bernstein bounds and sample variance penalization", *Proceedings of the 22nd Conference on Learning Theory* (COLT 2009), read in arXiv:0907.3740v1, numbering of v1: Theorem 4 and the sample variance defined before it.
