# Battaglini multidimensional cheap talk full revelation

With two perfectly informed senders and a state in Euclidean space of dimension at least two, cheap talk can reveal the state fully whenever the senders' bias vectors are linearly independent.

**Setting.** The state is $\theta\in\mathbb R^n$ with $n\ge 2$ and any prior. Senders $i=1,2$ observe $\theta$ and send messages simultaneously; the receiver then picks $y\in\mathbb R^n$. Payoffs are $u^R=-\|y-\theta\|^2$ and $u^i=-\|y-\theta-b_i\|^2$ with $b_i\in\mathbb R^n$.

**Theorem (Battaglini 2002).** If $b_1$ and $b_2$ are linearly independent, there is a perfect Bayesian equilibrium in which $y=\theta$ for every $\theta$.

One construction: since $b_2^\perp\not\subseteq b_1^\perp$, choose a line $S_2\subseteq b_2^\perp$ with

$$
\mathbb R^n=S_1\oplus S_2,\qquad S_1=b_1^\perp .
$$

Sender $i$ reports the component $m_i=\Pi_i\theta\in S_i$ of the decomposition and the receiver plays $y=m_1+m_2$, treating any message outside $S_i$ as its $\Pi_i$-component. A deviation by sender $i$ moves $y$ by some $d\in S_i\perp b_i$, changing her payoff to $-\|d\|^2-\|b_i\|^2\le-\|b_i\|^2$.

**Remark.** Battaglini also shows that, unlike the one-dimensional case, such fully revealing equilibria can be chosen robust to small noise in the senders' observations.

## Depends on

- [Sender–receiver cheap-talk game](sender-receiver-cheap-talk-game.md)

## Proof depends on

- [Sender–receiver cheap-talk game](sender-receiver-cheap-talk-game.md)

## Sources

- [Battaglini, M. (2002). Multiple Referrals and Multidimensional Cheap Talk. Econometrica 70, 1379–1401](https://doi.org/10.1111/1468-0262.00336)
