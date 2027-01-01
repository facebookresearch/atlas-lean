# Palfrey-Rosenthal threshold public good equilibria

In a game where a public good appears only if enough people pay, profiles with exactly the threshold number of contributors are efficient equilibria, while symmetric mixed equilibria leave the good unprovided with positive probability. These exist when one contributor is enough or all are needed, and otherwise only if the cost is not too high.

**Setting.** Players $i=1,\dots,n$, $n\ge2$, simultaneously choose to contribute or not. A contribution costs $c\in(0,1)$ and is not refunded. The good, worth $1$ to every player, is provided iff at least $k$ players contribute, where $1\le k\le n$. In a symmetric mixed profile each player contributes with probability $q$; let

$$
\phi(q)=\binom{n-1}{k-1}q^{k-1}(1-q)^{n-k}
$$

be the probability that exactly $k-1$ of the other players contribute.

**Theorem (Palfrey and Rosenthal 1984).**

1. Every profile in which exactly $k$ players contribute is a Nash equilibrium, provides the good, and maximizes total surplus, which equals $n-kc>0$.
2. A symmetric profile with $q\in(0,1)$ is a Nash equilibrium iff $\phi(q)=c$. If $k=1$ or $k=n$ there is exactly one such $q$. If $2\le k\le n-1$, there are exactly two such $q$ when $c<\phi\big(\tfrac{k-1}{n-1}\big)$, one when equality holds, and none otherwise.
3. In every symmetric equilibrium with $q\in(0,1)$ the good is provided with probability strictly less than one.

## Depends on

None.

## Proof depends on

None.

## Sources

- Palfrey and Rosenthal (1984), Participation and the provision of discrete public goods: a strategic analysis, Journal of Public Economics: [doi:10.1016/0047-2727(84)90023-9](https://doi.org/10.1016/0047-2727(84)90023-9)
