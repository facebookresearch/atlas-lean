# Meeting rates and the population equation for finitely many types

Let $S=\{1,\ldots,K\}$ with $K\ge 2$. Let $\Delta$ be the set of nonnegative row vectors indexed by $S$ with sum one. A continuous-time matching model has the following data:

- An initial distribution $p^0\in\Delta$.
- For distinct $k,r\in S$, a rate $\eta_{kr}\ge 0$ at which an agent changes from $k$ to $r$ without a meeting.
- For every ordered pair $k,l\in S$, a continuous function $\theta_{kl}:\Delta\to[0,\infty)$. At population distribution $p$, a type-$k$ agent meets type-$l$ agents at rate $\theta_{kl}(p)$. Require

    $$p_k\theta_{kl}(p)=p_l\theta_{lk}(p)\qquad(p\in\Delta)$$

    and require $p\mapsto p_k\theta_{kl}(p)$ to be Lipschitz on $\Delta$ in the Euclidean norm.

- For every ordered pair $k,l\in S$, a probability vector $\nu_{kl}\in\Delta$. Its entry $\nu_{kl,r}$ is the probability that the type-$k$ participant has type $r$ after meeting a type-$l$ participant.

For $p\in\Delta$ the [rate matrix](../../../../../Probability/markov-chains/finite-continuous-time-markov-chains/rate-matrices-of-finite-continuous-time-markov-c/is-rate-matrix.md) is defined by

$$R_{kr}(p)=\eta_{kr}+\sum_{l\in S}\theta_{kl}(p)\nu_{kl,r}\quad(r\ne k),\qquad R_{kk}(p)=-\sum_{r\ne k}R_{kr}(p).$$

The population equation for $x:[0,\infty)\to\Delta$ is

$$x(0)=p^0,\qquad x'(t)=x(t)R(x(t)),$$

with the time derivative taken from the right at zero.

## Depends on

- [Rate matrix](../../../../../Probability/markov-chains/finite-continuous-time-markov-chains/rate-matrices-of-finite-continuous-time-markov-c/is-rate-matrix.md)
- [Fréchet derivative at a point](../../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md) (the time derivative at interior dates)

## Proof depends on

None. This is a definition.

## Sources

- D. Duffie, L. Qiao and Y. Sun, [“Continuous Time Random Matching”](https://www.darrellduffie.com/uploads/1/4/8/0/148007615/aap-2025_dqs.pdf), *The Annals of Applied Probability* 35(3):1755–1790, 2025, §2, pp. 1757–1759, parameters (i)–(iv), footnote 10 and equations (1)–(2).
