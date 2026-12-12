# Krishna–Morgan model of expertise

Consulting a second expert who is biased in the same direction never helps the decision maker, while experts with opposing biases can together convey strictly more information than either alone.

**Setting.** Uniform-quadratic environment: $\theta\sim U[0,1]$, receiver payoff $-(y-\theta)^2$, expert $i\in\{1,2\}$ payoff $-(y-\theta-b_i)^2$ with $b_i\ne 0$. Both experts observe $\theta$; expert 1 speaks publicly, then expert 2, then the receiver acts.

**Theorem (Krishna and Morgan 2001).**

- Like biases: if $0<b_1\le b_2$ or $b_2\le b_1<0$, the receiver's ex ante payoff in every equilibrium of the two-expert game is at most her payoff in the most informative Crawford–Sobel equilibrium with expert 1 alone,

    $$
    \sup_{\text{eq.}}\mathbb E[-(y-\theta)^2]\le \max_{N:\,2N(N-1)|b_1|<1}\Big(-\frac{1}{12N^2}-\frac{b_1^2(N^2-1)}{3}\Big).
    $$

- Opposing biases: there are bias pairs with $b_1<0<b_2$ for which some equilibrium of the two-expert game gives the receiver strictly more than the best equilibrium with either expert alone.

## Expansion

- Show that with like biases any equilibrium is outcome-equivalent to a partition of $[0,1]$ whose boundary types obey the indifference conditions of the less biased expert.
- Compare with the Crawford–Sobel bound for $|b_1|$ using the closed-form loss of an $N$-step partition.
- For opposing biases, construct a semi-revealing equilibrium in which the second expert's threat to contradict disciplines the first.

## Depends on

- [Sender–receiver cheap-talk game](sender-receiver-cheap-talk-game.md)

## Proof depends on

- [Sender–receiver cheap-talk game](sender-receiver-cheap-talk-game.md)

## Sources

- [Krishna, V. and Morgan, J. (2001). A Model of Expertise. The Quarterly Journal of Economics 116, 747–775](https://doi.org/10.1162/00335530151144159)
