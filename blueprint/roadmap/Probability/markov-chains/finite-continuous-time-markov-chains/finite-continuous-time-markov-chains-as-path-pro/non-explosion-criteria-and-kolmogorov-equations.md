# Non-explosion criteria and Kolmogorov equations on a countable state space

Let $Q$ be a stable conservative $Q$-matrix on a countable set $I$, with exit rates $q_i=-q_{ii}$, and let $X$ be its [minimal chain](jump-and-holding-time-construction-for-minimal-ctmcs.md) with jump chain $(Y_n)$, jump times $J_n$ and explosion time $\zeta=\sup_nJ_n$. Fix an initial state $i$.

1. **Characterization.** $\mathbb P_i(\zeta=\infty)=1$ if and only if $\sum_{n\ge0}1/q_{Y_n}=\infty$ $\mathbb P_i$-almost surely, with $1/0=\infty$.
2. **Sufficient conditions.** The chain started at $i$ does not explode if any of the following holds:
   - (a) $\sup_{j\in I}q_j<\infty$;
   - (b) $i$ is recurrent for the jump chain;
   - (c) there are $c\ge0$ and $V:I\to[0,\infty)$ with finite sublevel sets $\{V\le m\}$ for every $m$, such that $\sum_jq_{kj}V(j)$ converges and $\sum_jq_{kj}V(j)\le c\,V(k)$ for every $k\in I$.
3. **Kolmogorov equations.** If the chain does not explode from any state, its transition function $P(t)=(p_{jk}(t))$ is honest, $\sum_kp_{jk}(t)=1$ for all $j$ and $t$, and it satisfies both the backward equation $P'(t)=QP(t)$ and the forward equation $P'(t)=P(t)Q$, entrywise, with $P(0)=I$.

Example: the linear birth–death chain on $\{0,1,2,\ldots\}$ with rates $q_{n,n+1}=bn$ and $q_{n,n-1}=dn$ ($b,d\ge0$) does not explode, by criterion (c) with $V(n)=n$: $\sum_jq_{nj}V(j)=(b-d)n\le b\,V(n)$.

## Depends on

- [Minimal continuous-time Markov chain on a countable state space](jump-and-holding-time-construction-for-minimal-ctmcs.md)

## Proof depends on

- [Minimal backward equation for a countable CTMC](minimal-backward-equation-for-countable-ctmcs.md)

## Expansion

A full expansion should cover the holding-time characterization, the bounded-rate and recurrence criteria, the Lyapunov criterion and the linear birth–death example. For the minimal transition function, distinguish honesty, the backward equation and the entrywise forward equation.

## Sources

- J. R. Norris, *Markov Chains*, Cambridge University Press (1997), <https://www.statslab.cam.ac.uk/~jrn10//Markov/>, Theorem 2.7.1 and §2.8 (holding-time criteria and Kolmogorov equations).
- S. P. Meyn and R. L. Tweedie, [*Stability of Markovian processes III: Foster–Lyapunov criteria for continuous-time processes*](https://doi.org/10.2307/1427522), *Advances in Applied Probability* 25(3) (1993), 518–548, §2, condition (CD0) and Theorem 2.1 (stopped drift argument with a norm-like function).
- F. M. Spieksma, [*Kolmogorov forward equation and explosiveness in countable state Markov processes*](https://doi.org/10.1007/s10479-012-1262-7), *Annals of Operations Research* 241 (2016), 3–22, §§1–2, equation (1.1) and Lemma 2.2 (entrywise integral equation and countable-state non-explosion criteria).
