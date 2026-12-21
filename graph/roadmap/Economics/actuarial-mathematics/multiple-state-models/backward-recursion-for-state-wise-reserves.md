# Backward recursion for state-wise reserves in a discrete-time Markov chain model

In the [discrete-time Markov chain model of a life contract](state-wise-reserve-in-a-markov-chain-model.md), with finite nonempty state space $S$, horizon $n \ge 0$, discount factor $v = 1/(1+i)$, stochastic matrices $p(k)$ for $0 \le k \le n-1$, state payments $a_j(k) = b_j(k) - \pi_j(k)$ for $0 \le k \le n$ and transition payments $a_{jl}(k)$ for $1 \le k \le n$ with $a_{jj}(k) = 0$, the state-wise reserves $V_\tau^s$ satisfy

$$V_n^s = b_s(n) - \pi_s(n) \qquad (s \in S)$$

and, for every date $0 \le \tau \le n-1$ and every state $s \in S$,

$$V_\tau^s = \sum_{j \in S} p_{sj}(\tau)\,\bigl(v\, V_{\tau+1}^j + v\, a_{sj}(\tau+1) + b_s(\tau)\bigr) - \pi_s(\tau).$$

So the reserves at date $\tau$ are determined by those at date $\tau + 1$, and all of them by backward recursion from date $n$. For $n = 0$ only the first identity applies, and it says $V_0^s = b_s(0) - \pi_s(0)$. Since the rows of $p(\tau)$ sum to $1$, the term $b_s(\tau)$ may equally be taken out of the sum.

## Remarks

The source's claims beyond the statement above. The source derives the recursion from $L_\tau = C_\tau + v L_{\tau+1}$ by conditioning on the state at date $\tau + 1$ (Section 4, equations (16) to (18), pp. 7–8) and calls it a discrete version of Thiele's differential equation (p. 8). Rearranged, it splits the premium $\pi_s(\tau)$ into the saving premium $v V_{\tau+1}^s - V_\tau^s$ and a risk premium (Theorem 4.1, equations (19) and (20), p. 8).

A continuous-time two-state form of Thiele's equation is stated on [Thiele's differential equation for a deterministic two-state policy](thiele-s-differential-equation.md).

## Depends on

- [State-wise actuarial reserve in a discrete-time Markov chain model](state-wise-reserve-in-a-markov-chain-model.md)

## Proof depends on

None.

## Sources

- W. Hürlimann, "Biometric Solvency Risk for Portfolios of General Life Contracts (II) The Markov Chain Approach", in N. Banaitiene (ed.), *Risk Management: Current Issues and Challenges*, IntechOpen, 2012, Chapter 1, pp. 3–30, doi:10.5772/48374, <https://www.intechopen.com/chapters/38969>: Section 4, equation (18), p. 8 (the backward recursive reserve formula, derived from equations (16) and (17) on pp. 7–8); Section 3, equations (12), (14) and (15), p. 7 (the cash flow, prospective loss and reserve, which the identity at date $n$ evaluates with no payment after date $n$, the definition page's horizon).
