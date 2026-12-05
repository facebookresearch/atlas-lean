# Stationary law of the M/M/1 queue-length process

Let $X_t$ be the number in the system at time $t$, with arrival rate $\lambda\ge0$ and service rate $\mu>0$. Its state space is $\{0,1,2,\ldots\}$. At $0$ the only possible jump is up, with $q(0,1)=\lambda$; there is no downward jump. At $n\ge1$ the rates are $q(n,n+1)=\lambda$ and $q(n,n-1)=\mu$. All other off-diagonal rates vanish, and $q(n,n)$ is minus the total exit rate. Write $\rho=\lambda/\mu$. From every initial state the chain is nonexplosive, and:

- If $0<\lambda<\mu$, the chain is irreducible and positive recurrent. Its unique stationary probability is $\pi_n=(1-\rho)\rho^n$, and the law at time $t$ converges to $\pi$ in total variation. Almost surely,
  $$\lim_{t\to\infty}\frac1t\int_0^t X_s\,ds=\frac{\rho}{1-\rho}.$$
- If $\lambda=\mu$, the chain is null recurrent; if $\lambda>\mu$, it is transient. In both cases it is irreducible, has no stationary probability, and almost surely $t^{-1}\int_0^t\mathbf1_{\{X_s=j\}}\,ds\to0$ for every fixed state $j$.
- If $\lambda=0$, the chain is absorbed at $0$ in finite time almost surely. Its unique stationary probability and its limiting law are $\delta_0$.

## The clock and the balance equations

Use a Poisson clock of rate $c=\lambda+\mu$. Mark each ring independently as an arrival with probability $p=\lambda/c$ or a potential service completion with probability $d=\mu/c$, independently of the clock. The two updates are $n\mapsto n+1$ and $n\mapsto\max(n-1,0)$. A service ring at $0$ is a self event, **not** a jump. Thus the true holding time has rate $c$ at a positive state and rate $\lambda$ at $0$ (infinite holding time when $\lambda=0$). There are at most as many jumps as rings, hence only finitely many on each bounded time interval.

The transition matrix at rings is $K=I+Q/c$. Conditioning on the number of rings gives the transition probabilities in continuous time:

$$P_t=e^{-ct}\sum_{k=0}^{\infty}\frac{(ct)^k}{k!}K^k.$$

For a probability row $a$, $aQ=0$ means $aK=a$, so the mixture gives $aP_t=a$ at every time. Conversely, if $aP_t=a$ for all $t$, the zero- and one-ring terms give $aP_t=a+ct(aK-a)+O(t^2)$ in $\ell^1$: the mass of two or more rings is $O(t^2)$ and $\|aK^k\|_1=1$. Thus $aK=a$. This justifies using balance to test *invariance*, even on this infinite state space.

Put $J_n=\lambda a_n-\mu a_{n+1}$. The balance equation at $0$ is $J_0=0$, and at each $n\ge1$ it is $J_{n-1}=J_n$. Hence all fluxes vanish, and conversely vanishing fluxes give every balance equation. The recursion $a_{n+1}=\rho a_n$ normalizes to the stated geometric law for $0<\rho<1$, and admits no probability solution for $\rho\ge1$. For $\rho=0$ it gives $a_n=0$ for $n\ge1$.

These are time-stationary weights, not the weights at **true jumps**. For example, take $\lambda=\mu/2$. The time-stationary ratio $\pi_1/\pi_0$ is $1/2$. The true jump chain always goes from $0$ to $1$, and goes from $1$ to $0$ with probability $2/3$; balance across this cut requires a ratio of $3/2$ instead.

## The stable queue: returns, convergence and the area under the path

When $0<\lambda<\mu$, adjacent states communicate in both directions. The countable-chain positive-recurrence theorem applies: the rates are conservative, the exit rates are finite, nonexplosion holds from every state, and the balance solution is a probability. In particular every state has finite mean return time after departure. For convergence, the ring chain $K$ is also irreducible, has invariant probability $\pi$, and is aperiodic since $K(0,0)=d>0$. The convergence theorem for irreducible aperiodic countable chains with invariant probability gives $K^k(i,\cdot)\to\pi$ in total variation for every $i$. In the Poisson mixture the distance is at most the mean of these distances at the ring count. The count tends to infinity almost surely and the distances are bounded by one, giving the asserted continuous-time limit.

A limit in distribution does not prove the path average for the unbounded function $n\mapsto n$. A cycle starts on entry to $0$ and ends on the next entry **after a departure**. Its length $L$ includes the initial exponential hold at $0$. One can bound its mean directly. Write $Y_m$ for the state after $m$ rings and $H$ for the number of rings to hit $0$ from $i>0$. Summing the mean increment $p-d$ at each step before $H$ gives $0\le\mathbb E_iY_{m\wedge H}=i-(d-p)\mathbb E_i(m\wedge H)$. Thus $\mathbb E_i H\le i/(d-p)$ by monotone convergence. Ring spacings are independent of these marks, so the mean time from $1$ to $0$ is at most $1/[c(d-p)]=1/(\mu-\lambda)$. In particular $0<\mathbb E L\le1/\lambda+1/(\mu-\lambda)$. Successive cycles are independent copies by the fresh clocks and marks on return. Write $b_j=\mathbb E_0\int_0^L\mathbf1_{\{X_s=j\}}\,ds$. Within a complete cycle, the numbers of upward and downward crossings of the edge $(j,j+1)$ are equal, since the path begins and ends at $0$. Their expectations are $\lambda b_j$ and $\mu b_{j+1}$: on each visit to a state of exit rate $r$, the mean hold is $1/r$ and the probability the next jump uses an edge of rate $q$ is $q/r$. Sum these contributions over visits, excluding the terminal entry, by nonnegativity. Thus $(b_j/\mathbb E L)_j$ satisfies balance and sums to one by Tonelli; it equals $\pi$.

The cycle reward $R=\int_0^L X_s\,ds$ is nonnegative. Tonelli now applies to the **cycle expectation**, without interchanging a long-time limit and an infinite sum:

$$\frac{\mathbb E R}{\mathbb E L}=\sum_{j\ge0} j\frac{b_j}{\mathbb E L}=(1-\rho)\sum_{j\ge1}j\rho^j=\frac{\rho}{1-\rho}<\infty.$$

The renewal-reward theorem applies to the i.i.d. pairs $(L_k,R_k)$: the unfinished cycle earns between zero and its full reward. Explicitly, if $m$ cycles are complete by $t$, the time divided by $m$ tends to $\mathbb E L$ by the strong law at the two enclosing cycle endpoints. The accumulated reward lies between $\sum_{k=1}^mR_k$ and $\sum_{k=1}^{m+1}R_k$; both divided by $m$ tend to $\mathbb E R$. From any other start the first hit of $0$ is finite almost surely by irreducible recurrence. Its initial path segment has finite area by nonexplosion and does not change the limit.

## The critical, overloaded and zero-arrival cases

**Critical load.** Suppose $\lambda=\mu$ and fix $j\ge0$. Above $j$ the chain at rings is a simple symmetric walk. Between $j$ and $j+M$, started at $j+k$ with $0<k<M$, the probability of hitting $j$ first is $1-k/M$ and the mean number of rings to either endpoint is $k(M-k)$. Indeed exit has finite mean (a block of $M$ up marks suffices), and these functions solve the first-step recurrences: the hit probability is the average of the two neighbors with boundary values $1,0$; the mean is one plus the average with boundary values $0,0$. The solutions are unique by the finite-interval maximum principle. Letting $M\to\infty$ gives almost-sure hitting of $j$ from above. From below $j>0$, each disjoint block of $j$ marks has probability $2^{-j}$ of being all up; such a block forces a hit if the chain is still below $j$. Thus the chain also hits $j$ almost surely from below.

From $j+1$, the mean time to hit $j$ is at least $(M-1)/c$ for every $M\ge2$: up to the first endpoint the mean time per ring is $1/c$, independently of the marks. This lower bound diverges. On leaving $j$ there is positive probability of stepping up to $j+1$ (probability one at $j=0$). Thus the cycles from entry to $j$ through departure and re-entry are almost surely finite but have infinite mean length. Each cycle spends just its initial hold at $j$, of finite mean $1/\lambda$ at $0$ and $1/c$ elsewhere.

Measure time from the first hit of $j$. For i.i.d. cycle lengths $L_k$, the strong law applied to $\min(L_k,B)$ and then $B\uparrow\infty$ through integers gives $(L_1+\cdots+L_m)/m\to\infty$ almost surely. Hence the number $m=m(t)$ of completed cycles tends to infinity but $m/t\to0$. The occupation time through $t$ is at most the sum of the first $m+1$ initial holds, including the current one. Its ratio to $t$ tends to zero by the strong law for these finite-mean holds. This holds for all $j$ on the intersection of countably many probability-one events.

**Overload.** If $\lambda>\mu$, the unreflected walk driven by the same marks, started at $X_0$, has i.i.d. increments $+1,-1$ of mean $p-d>0$. It tends to $+\infty$ by the strong law. Reflection only raises the queue relative to this walk, and the ring count tends to infinity. Hence $X_t\to\infty$ almost surely: unlike at critical load, each fixed state is visited only finitely often, and its time fraction is zero.

**No arrivals.** If $\lambda=0$, from $i>0$ there are exactly $i$ downward jumps to absorption, separated by independent $\operatorname{Exp}(\mu)$ holds. Their finite sum is the absorption time; from $0$ it is zero. The chance of not yet being absorbed tends to zero, giving convergence to $\delta_0$. The boundary balance recursion above proves uniqueness without invoking irreducibility.

## Depends on

- [Jump-and-holding-time construction of a minimal CTMC](../../markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/jump-and-holding-time-construction-for-minimal-ctmcs.md): the countable-state chain specified by its rates, including the infinite hold at a zero exit rate.

## Proof depends on

- [Non-explosion criteria on a countable state space](../../markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/non-explosion-criteria-and-kolmogorov-equations.md): the bounded-exit-rate criterion, realized here by a single Poisson clock.
- [Balance distribution of the M/M/1 queue](mm1-balance-distribution.md): solves the adjacent balance relations; the clock construction supplies the implication for the transition probabilities.
- [Invariant laws and positive recurrence for countable continuous-time chains](../../markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/positive-recurrence-and-invariance-for-countable-ctmcs.md): a normalized balance solution gives finite mean return times under irreducibility and nonexplosion.
- [Total-variation convergence for countable continuous-time chains](../../markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/total-variation-convergence-for-countable-ctmcs.md): convergence from each starting state, here obtained from the aperiodic chain at clock rings.
- [Renewal-reward theorem](../../point-processes/renewal-processes/renewal-reward-theorem.md): the cycle ratio for a finite-mean cycle and integrable total reward, including the partial-cycle bound.
- [Strong law for i.i.d. observations](../../../Dynamics/ergodic-theory/birkhoff-ergodic-theorem/tendsto-average-coordinates-ae.md): applied to integrable cycle quantities, bounded truncations of critical return times, and the signed clock marks.

## Expansion

The renewal-reward link is not a general occupation theorem for countable continuous-time chains. The step from continuous-time return-cycle occupations to an integrable, possibly unbounded state reward is supplied here for $f(n)=n$, rather than taken from a separate graph node. A reusable occupation statement should specify the initial state, the clock-time integral and its integrability hypothesis, and distinguish the infinite-mean return argument for fixed-state fractions.

## Sources

- K. Sigman, *Continuous-time Markov chains*, lecture notes, Columbia University, 2009, <http://www.columbia.edu/~ks20/stochastic-I/stochastic-I-CTMC.pdf>, §1.6, §1.8 Proposition 1.1, §1.10 Proposition 1.2, §1.12 Theorem 1.1, and the M/M/1 example (22)–(25)
- I. Adan and J. Resing, *Queueing Systems*, lecture notes, Eindhoven University of Technology, <https://www.win.tue.nl/~iadan/queueing.pdf>, §4.2–4.3
