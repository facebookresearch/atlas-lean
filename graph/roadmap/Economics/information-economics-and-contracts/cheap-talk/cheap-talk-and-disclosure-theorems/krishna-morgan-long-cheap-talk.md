# Krishna–Morgan multistage conversation

Letting the uninformed receiver also speak, and allowing a second round of talk, strictly improves on every one-shot Crawford–Sobel equilibrium for both parties when the bias is small.

**Setting.** Uniform-quadratic game with bias $b>0$: $\theta\sim U[0,1]$, $u^R=-(y-\theta)^2$, $u^S=-(y-\theta-b)^2$. In the conversation game, the sender and receiver first exchange messages simultaneously (a face-to-face meeting); depending on the outcome, the sender may then send a further message, after which the receiver acts.

**Theorem (Krishna and Morgan 2004).** If $0<b<\tfrac18$, the conversation game has an equilibrium whose ex ante payoffs for both sender and receiver strictly exceed their payoffs in every equilibrium of the one-round game.

In this environment ex ante payoffs satisfy

$$
\mathbb E[u^S]=\mathbb E[u^R]-b^2
$$

for any equilibrium, so a receiver improvement is automatically a Pareto improvement.

## Expansion

- In the first round the sender partially reveals whether $\theta$ is low, and a jointly controlled lottery from simultaneous messages decides whether further talk occurs.
- After the lottery, play continues with a Crawford–Sobel partition on the residual interval, with the low type's indifference pinned down by the lottery probability.
- Compute the receiver's ex ante loss and compare it with the best one-round loss $\tfrac{1}{12N^2}+\tfrac{b^2(N^2-1)}{3}$.

## Depends on

- [Sender–receiver cheap-talk game](sender-receiver-cheap-talk-game.md)

## Proof depends on

- [Sender–receiver cheap-talk game](sender-receiver-cheap-talk-game.md)

## Sources

- [Krishna, V. and Morgan, J. (2004). The art of conversation: eliciting information from experts through multi-stage communication. Journal of Economic Theory 117, 147–179](https://doi.org/10.1016/j.jet.2003.09.008)
