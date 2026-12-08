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

A full proof page must establish the following.

- **Characterization and elementary criteria.** Condition on the jump chain, so that $\zeta=\sum_n S_{n+1}$ is a sum of independent holding times. A zero rate gives an infinite holding time. Otherwise, a finite sum of reciprocal rates gives a finite conditional mean of $\zeta$. If the sum diverges, use the conditional Laplace transform at argument $1$: each holding time contributes $(1+1/q_{Y_n})^{-1}$ to the product. The inequality $\log(1+x)\ge\tfrac12\min(x,1)$ for $x\ge0$ makes the product zero in the limit, so $\zeta=\infty$ almost surely conditional on that jump sequence. Deduce (a) from the uniform rate bound and (b) from repeated visits to $i$.
- **Lyapunov criterion.** Let $K_m=\{V\le m\}$ and let $\tau_m$ be the first exit from $K_m$, for $m>V(i)$. Freeze the chain at the state reached on exit; the stopped chain has bounded rates. To apply Dynkin's formula, first use $V\wedge L$ with $L\ge m$: its drift inside $K_m$ is at most $QV$ because the cutoff leaves the diagonal term unchanged and only lowers the nonnegative off-diagonal terms. Outside $K_m$ its drift is zero. Apply Gronwall to the stopped chain and then let $L\to\infty$ by monotone convergence to obtain $\mathbb E_i[V(X_{t\wedge\tau_m})]\le V(i)e^{ct}$. On $\{\tau_m\le t\}$ the stopped value exceeds $m$, so $\mathbb P_i(\tau_m\le t)\le V(i)e^{ct}/m$. An explosion by $t$ must exit each finite $K_m$ by $t$, since the rates in $K_m$ are bounded. Let $m\to\infty$ for each fixed $t$, then apply the criterion to the linear birth–death example.
- **Honesty and backward equation.** Use $\sum_j p_{ij}(t)=\mathbb P_i(t<\zeta)$ for honesty. The [minimal backward equation](minimal-backward-equation-for-countable-ctmcs.md) holds without using honesty.
- **Forward equation.** Use the last jump into a fixed destination $j$, keeping the no-jump term separate. With $g_{ij}(s)=\sum_{k\ne j}p_{ik}(s)q_{kj}$, establish the last-jump identity

  $$p_{ij}(t)=\delta_{ij}e^{-q_jt}+\int_0^t e^{-q_j(t-s)}g_{ij}(s)\,ds.$$

  The last-jump identity bounds $\int_0^T g_{ij}(s)\,ds\le e^{q_jT}$ uniformly in the starting state $i$. For continuity of $g_{ij}$, apply the first-jump decomposition at $i$ to the off-diagonal sum. Its zero-jump term is $e^{-q_i t}q_{ij}$ if $i\ne j$ and zero if $i=j$. By Tonelli's theorem, the remaining term is the integral of $e^{-q_i(t-s)}\sum_{k\ne i}q_{ik}g_{kj}(s)$ on $[0,t]$. The uniform integral bound and $\sum_{k\ne i}q_{ik}=q_i<\infty$ make the sum integrable on each bounded interval. This convolution is continuous (including at zero). Thus the forward equation follows by differentiating the last-jump integral with its continuous integrand, not by differentiating an infinite sum or from the conservation of row mass. At $t=0$ take the right derivative.

## Sources

- J. R. Norris, *Markov Chains*, Cambridge University Press (1997), <https://www.statslab.cam.ac.uk/~jrn10//Markov/>, Theorem 2.7.1 and §2.8 (holding-time criteria and Kolmogorov equations).
- S. P. Meyn and R. L. Tweedie, [*Stability of Markovian processes III: Foster–Lyapunov criteria for continuous-time processes*](https://doi.org/10.2307/1427522), *Advances in Applied Probability* 25(3) (1993), 518–548, §2, condition (CD0) and Theorem 2.1 (stopped drift argument with a norm-like function).
- F. M. Spieksma, [*Kolmogorov forward equation and explosiveness in countable state Markov processes*](https://doi.org/10.1007/s10479-012-1262-7), *Annals of Operations Research* 241 (2016), 3–22, §§1–2, equation (1.1) and Lemma 2.2 (entrywise integral equation and countable-state non-explosion criteria).
