# State-wise actuarial reserve in a discrete-time Markov chain model

Let $S$ be a finite nonempty set of states, let $n \ge 0$ be an integer horizon, and let $i > -1$ be a flat annual interest rate with discount factor $v = 1/(1+i)$. For each date $k = 0, 1, \dots, n-1$ let $p(k) = (p_{jl}(k))_{j, l \in S}$ be a [stochastic matrix](../../../Probability/markov-chains/stationary-laws-reversibility-and-absorption-in-finite-chains/kolmogorov-s-criterion-for-reversibility/stochastic-matrix.md) of one-step transition probabilities: $p_{jl}(k) \ge 0$ and $\sum_{l \in S} p_{jl}(k) = 1$ for every $j \in S$. A contract makes two kinds of payments, all real numbers:

- a payment $a_j(k) = b_j(k) - \pi_j(k)$ at date $k \in \{0, \dots, n\}$ if it is in state $j$ at date $k$, where $b_j(k)$ is the benefit and $\pi_j(k) \ge 0$ the premium;
- a payment $a_{jl}(k)$ at date $k \in \{1, \dots, n\}$ if it was in state $j$ at date $k-1$ and is in state $l$ at date $k$, with $a_{jj}(k) = 0$ (no payment without a change of state).

No payment is made after date $n$.

For a start date $\tau \in \{0, \dots, n\}$ and a start state $s \in S$, the chain started in $s$ at $\tau$ is the random path $(X_\tau, X_{\tau+1}, \dots, X_n)$ in $S$ with $X_\tau = s$ and

$$\mathbb P(X_{\tau+1} = j_{\tau+1}, \dots, X_n = j_n) = \prod_{k=\tau}^{n-1} p_{j_k j_{k+1}}(k), \qquad j_\tau = s,$$

for all $j_{\tau+1}, \dots, j_n \in S$; for $\tau = n$ the path is the single state $s$. The cash flow of the year $[k, k+1]$, valued at date $k$, is

$$C_k = a_{X_k}(k) + v\, a_{X_k X_{k+1}}(k+1) \quad (\tau \le k \le n-1), \qquad C_n = a_{X_n}(n),$$

the time-$\tau$ prospective loss is $L_\tau = \sum_{k=\tau}^{n} v^{k-\tau} C_k$, which is $a_s(n)$ when $\tau = n$, and the state-$s$ time-$\tau$ actuarial reserve is the expectation

$$V_\tau^s = \mathbb E[L_\tau],$$

a finite sum over the paths weighted by the probabilities above.

## Remarks

The source's claims beyond the statement above. The source takes one Markov chain $(X_k)_{k \ge 0}$ with $p_{jl}(k) = \mathbb P(X_{k+1} = l \mid X_k = j)$ and defines the reserve as the conditional expectation $\mathbb E[L_\tau \mid X_\tau = s]$ (Section 3, equations (11) and (15), p. 7). Its sums run over all dates $k \ge \tau$ (equations (13) and (14), p. 7); the payment functions of its $n$-year endowment contract end at date $n$ (Section 7.2, pp. 21–22).

This page's own choices: the state space is nonempty; $i > -1$, so that $v$ is defined; no payment is made after a horizon $n$, so that every sum is finite; and the chain is started in $s$ at date $\tau$, so that $V_\tau^s$ is defined for every state $s$, also for a state that a chain started at date $0$ reaches at date $\tau$ with probability zero.

## Depends on

- [Stochastic matrix](../../../Probability/markov-chains/stationary-laws-reversibility-and-absorption-in-finite-chains/kolmogorov-s-criterion-for-reversibility/stochastic-matrix.md)

## Proof depends on

None; this is a definition.

## Sources

- W. Hürlimann, "Biometric Solvency Risk for Portfolios of General Life Contracts (II) The Markov Chain Approach", in N. Banaitiene (ed.), *Risk Management: Current Issues and Challenges*, IntechOpen, 2012, Chapter 1, pp. 3–30, doi:10.5772/48374, <https://www.intechopen.com/chapters/38969>: Section 3, pp. 6–7 (state space, payment functions with $a_{jj} = 0$, benefit and premium split with $\pi_j(k) \ge 0$, flat interest rate, equations (11) to (15) for the transition probabilities, the cash flow, the prospective loss and the state-wise reserve); Section 7.2, pp. 21–22 (payments of an $n$-year contract, ending at date $n$).
