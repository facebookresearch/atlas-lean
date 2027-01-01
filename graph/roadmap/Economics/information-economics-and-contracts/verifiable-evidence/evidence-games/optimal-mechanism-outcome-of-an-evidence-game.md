# Optimal mechanism outcome of an evidence game

With the notation of [Evidence game](evidence-game.md), the principal commits to a reward scheme $\rho:T\to\mathbb R$ before the agent sends a message. Its outcome assigns type $t$ the reward $\pi_t=\max_{s\in L(t)}\rho(s)$. The principal's expected payoff at a vector $\pi\in\mathbb R^T$ is

$$
H(\pi)=\sum_{t\in T}p_t h_t(\pi_t).
$$

A vector $\pi$ is an optimal mechanism outcome if and only if it is the outcome of some reward scheme and $H(\pi')\le H(\pi)$ for the outcome $\pi'$ of every reward scheme.

## Sources

- S. Hart, I. Kremer and M. Perry, *Evidence Games: Truth and Commitment*, American Economic Review 107(3) (2017), 690–713, [Section III.E, p. 701](https://math.huji.ac.il/~hart/papers/st-ne-aer.pdf), mechanisms, equation (3) and optimality.
