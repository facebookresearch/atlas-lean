# Equilibrium of an evidence game

In the game $\Gamma$ without commitment (see [Evidence game](evidence-game.md)), the agent observes the type $t\in T$ and sends a message $s$. A strategy $\sigma$ assigns each $t$ a probability distribution $\sigma(\cdot\mid t)$ on $T$ supported in $L(t)$. The principal chooses the reward $\rho(s)\in\mathbb R$ after seeing $s$.

With prior $p$, the probability of message $s$ is $\bar\sigma(s)=\sum_{t\in T}p_t\sigma(s\mid t)$. When this is positive, the posterior $q(s)$ has entries $q_t(s)=p_t\sigma(s\mid t)/\bar\sigma(s)$. Write $v(q)$ for the peak of the principal's payoff under belief $q$.

The pair $(\sigma,\rho)$ is an equilibrium if and only if both conditions hold:

- (A) For every $t,s\in T$ with $\sigma(s\mid t)>0$, the reward $\rho(s)$ equals $\max_{r\in L(t)}\rho(r)$.
- (P) For every $s\in T$ with $\bar\sigma(s)>0$, the reward $\rho(s)$ equals $v(q(s))$.

Its outcome is the vector $\pi$ with $\pi_t=\max_{s\in L(t)}\rho(s)$ for each type $t$.

## Sources

- S. Hart, I. Kremer and M. Perry, *Evidence Games: Truth and Commitment*, American Economic Review 107(3) (2017), 690–713, [Section III.C, p. 699](https://math.huji.ac.il/~hart/papers/st-ne-aer.pdf), conditions (A), (P) and equation (2).
