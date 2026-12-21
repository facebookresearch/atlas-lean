# Backward recursion for state-wise reserves with state- and date-dependent discount factors

Take the [discrete-time Markov chain model of a life contract](state-wise-reserve-in-a-markov-chain-model.md), with finite nonempty state space $S$, horizon $n \ge 0$, stochastic matrices $p(k)$ for $0 \le k \le n-1$, state payments $a_j(k)$ for $0 \le k \le n$ and transition payments $a_{jl}(k)$ for $1 \le k \le n$ with $a_{jj}(k) = 0$, but replace the flat discount factor by one-period discount factors $v_j(k) > 0$ for $j \in S$ and $0 \le k \le n-1$. For the chain started in $s$ at date $\tau$, value a payment made at date $m \ge \tau$ at date $\tau$ by multiplying it by $\prod_{k=\tau}^{m-1} v_{X_k}(k)$ (the empty product is $1$), and let $W_\tau^s$ be the expected sum of all payments at dates $\tau, \dots, n$ valued in this way. Then $W_n^s = a_s(n)$ for every $s \in S$ and, for every date $0 \le \tau \le n-1$ and every state $s \in S$,

$$W_\tau^s = a_s(\tau) + v_s(\tau) \sum_{j \in S} p_{sj}(\tau)\,\bigl(a_{sj}(\tau+1) + W_{\tau+1}^j\bigr).$$

## Expansion

- A settled source that states this recursion with discount factors depending on the state and the date is to be located and checked before the statement is relied on.
- With $v_j(k) = v$ for all $j$ and $k$, $W_\tau^s$ is the state-wise reserve $V_\tau^s$ and the recursion is the one on [Backward recursion for state-wise reserves in a discrete-time Markov chain model](backward-recursion-for-state-wise-reserves.md), which follows a published source.

## Depends on

- [State-wise actuarial reserve in a discrete-time Markov chain model](state-wise-reserve-in-a-markov-chain-model.md)

## Proof depends on

None.
