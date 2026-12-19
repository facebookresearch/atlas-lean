# Backlog transition matrix in finite slotted Aloha

Consider slotted Aloha with $m\ge 1$ nodes and no buffering (6a). Slot $t$
is the time interval $[t,t+1)$, for $t=0,1,\ldots$. Packet arrivals at the
nodes are independent Poisson processes of rate $\lambda/m$ each, with
$\lambda\ge 0$, started at time $-1$, so that every slot, slot $0$ included,
has a preceding slot of arrivals. A node that is unbacklogged at the start of
slot $t$ sends a new packet in slot $t$ exactly when at least one packet
arrived at it during the preceding interval $[t-1,t)$; arrivals at a node that
is backlogged at the start of slot $t$ are discarded. In each slot, each
backlogged node retransmits on a fresh Bernoulli trial of parameter $q_r$,
with fixed $0<q_r\le 1$; these trials are independent across nodes and slots
and independent of the arrivals. The set of nodes backlogged at the start of
slot $0$ is fixed. Let $N_t$ be the number of backlogged nodes at the start of
slot $t$, for $t=0,1,\ldots$. The backlogged set at the start of slot $t$ is
determined by the attempts and feedback of the earlier slots, so it is
independent of the arrivals during $[t-1,t)$ and of the retry trials of slot
$t$.

Put $q_a=1-e^{-\lambda/m}$. For a state $n\in\{0,\ldots,m\}$ and an integer
$i$, write

$$Q_a(i,n)=\binom{m-n}{i}q_a^i(1-q_a)^{m-n-i},\qquad 0\le i\le m-n,$$

$$Q_r(i,n)=\binom{n}{i}q_r^i(1-q_r)^{n-i},\qquad 0\le i\le n,$$

with each mass zero outside its indicated range and $0^0=1$. These are the
binomial masses of parameters $(m-n,q_a)$ and $(n,q_r)$: in a slot that starts
in state $n$, they are the probabilities that exactly $i$ of the $m-n$
unbacklogged nodes send a new packet and that exactly $i$ of the $n$
backlogged nodes retransmit, respectively.

The process $(N_t)$ is a Markov chain on $\{0,\ldots,m\}$ with respect to its
natural filtration. Its transition matrix $P$ has the following entries for
states $n$ and $n+i$, where $i$ is a signed integer:

$$P_{n,n+i}=\begin{cases}
Q_a(i,n), & 2\le i\le m-n,\\
Q_a(1,n)[1-Q_r(0,n)], & i=1,\\
Q_a(1,n)Q_r(0,n)+Q_a(0,n)[1-Q_r(1,n)], & i=0,\\
Q_a(0,n)Q_r(1,n), & i=-1,\\
0, & i<-1.
\end{cases}$$

In one slot the backlog can fall by at most one.

## Depends on

- [Idealized slotted multiaccess model](idealized-slotted-multiaccess-model.md)
- [Poisson process](../../../Probability/point-processes/poisson-processes/is-poisson-process.md)
- [Bernoulli random variable](../../../Probability/distributions/discrete/poisson-binomial-distribution/poisson-binomial-law/is-bernoulli-rv.md)
- [Independent random variables](../../../Probability/foundations/independent-events-and-random-variables/independence/i-indep-fun.md)
- [Binomial law as a probability measure](../../../Probability/central-limit-theorems/poisson-limit-theorem/binomial-prob-measure.md)
- [Stochastic matrix](../../../Probability/markov-chains/kolmogorov-s-criterion-for-reversibility/stochastic-matrix.md)
- [Natural filtration of a family of functions](../../../Probability/stochastic-processes/filtrations/filtration-natural.md)
- [Finite-state Markov chain with a given transition matrix](../../../Probability/markov-chains/finite-markov-chains/is-finite-markov-chain.md)

## Proof depends on

- [Functions of disjoint blocks of independent random variables](../../../Probability/foundations/independent-events-and-random-variables/pi-systems-and-independence/independent-disjoint-blocks-functions.md)
- [Point probabilities of the Poisson law](../../../Probability/central-limit-theorems/poisson-limit-theorem/poisson-prob-measure-real-singleton.md)
- [Binomial distribution of a sum of i.i.d. Bernoulli variables](../../../Probability/distributions/discrete/poisson-binomial-distribution/poisson-binomial-law/bernoulli-sum-pmf-iid.md)

## Sources

- D. Bertsekas and R. Gallager, *Data Networks*, 2nd ed., Prentice Hall, 1992,
  [first author's copy of Chapter 4](https://web.mit.edu/dimitrib/www/Multiaccess_Data_Nets.pdf),
  §4.2.1, pp. 275–276, assumptions 1–5 and 6a; §4.2.2, p. 277, transmission of
  a new packet in the first slot after its arrival; pp. 278–279, retry rule,
  transmission by an unbacklogged node after arrivals during the previous
  slot, the probability $q_a$, (4.1)–(4.3), the Markov chain description and
  Fig. 4.3.
