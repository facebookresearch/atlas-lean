# Dessein authority versus communication

In the uniform-quadratic sender–receiver model, a principal does better by handing the decision to a biased but informed agent than by keeping authority and listening to cheap talk whenever informative communication is possible.

**Setting.** The state is $\theta\sim U[0,1]$, observed only by the agent. The principal's loss from decision $y\in\mathbb{R}$ is $(y-\theta)^2$ and the agent's is $(y-\theta-b)^2$, with bias $b>0$. Under communication the agent sends a costless message and the principal decides; the most informative equilibrium partitions $[0,1]$ into $N$ intervals, where $N$ is the largest integer with $2N(N-1)b<1$, and gives the principal expected loss

$$
L_N(b)=\frac{1}{12N^2}+\frac{b^2(N^2-1)}{3}.
$$

Under delegation, in the sense of the [authority-allocation game](authority-allocation-game.md), the agent chooses $y=\theta+b$, so the principal's loss is $b^2$.

**Theorem (Dessein 2002).** Delegation gives the principal strictly lower expected loss than every cheap-talk equilibrium if and only if $b<1/\sqrt{12}$. In particular, whenever informative communication is possible ($b<1/4$), delegation strictly dominates communication.

## Expansion

- For $N\ge2$, $(N^2-1)/3\ge1$, so $L_N(b)\ge\frac{1}{12N^2}+b^2>b^2$.
- For $N=1$ the loss is $1/12$, which exceeds $b^2$ iff $b<1/\sqrt{12}$.
- Informative equilibria exist iff $b<1/4<1/\sqrt{12}$, giving the final claim.

## Depends on

- [Allocation of decision authority](authority-allocation-game.md)

## Proof depends on

- [Allocation of decision authority](authority-allocation-game.md)

## Sources

- [Dessein (2002), Authority and Communication in Organizations, Review of Economic Studies 69, 811–838](https://doi.org/10.1111/1467-937x.00227)
