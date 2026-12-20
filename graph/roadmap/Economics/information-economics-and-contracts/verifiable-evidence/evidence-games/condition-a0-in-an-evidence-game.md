# Condition (A0) in an evidence game

For the types $T$ and message sets $L(t)$ of [Evidence game](evidence-game.md), write $\sigma(s\mid t)$ for the weight of message $s$ at type $t$ and $\rho(s)$ for its reward. Condition (A0) on $(\sigma,\rho)$ is the following implication for each $t\in T$:

$$
\rho(t)=\max_{s\in L(t)}\rho(s)\quad\Longrightarrow\quad \sigma(t\mid t)=1.
$$

For a strategy, this means that a type reports itself with certainty whenever doing so gives a highest available reward, even in a tie.

## Sources

- S. Hart, I. Kremer and M. Perry, *Evidence Games: Truth and Commitment*, American Economic Review 107(3) (2017), 690–713, [Section III.D, p. 700](https://math.huji.ac.il/~hart/papers/st-ne-aer.pdf), condition (A0).
