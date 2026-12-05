# Hitting probabilities of finite birth–death chains

Let $N\ge1$ be an integer. Consider a continuous-time Markov chain on $\{0,\ldots,N\}$
with jumps only between neighbors. At $0<j<N$ the rate from $j$ to $j+1$
is $\lambda_j>0$ and the rate to $j-1$ is $\mu_j>0$. All rates are finite;
the endpoints need not be absorbing. Write $\mathbb P_i$ for the law started
at $i$ and $\tau_a=\inf\{t\ge0:X_t=a\}$, with $\inf\varnothing=\infty$.
Set

$$
\rho_0=1,\qquad \rho_k=\prod_{j=1}^k\frac{\mu_j}{\lambda_j}\quad(1\le k<N),
\qquad S(i)=\sum_{k=0}^{i-1}\rho_k\quad(0\le i\le N).
$$

Then the probability of hitting **the lower endpoint first** is

$$
h_i=\mathbb P_i(\tau_0<\tau_N)=1-\frac{S(i)}{S(N)}
=\frac{\sum_{k=i}^{N-1}\rho_k}{\sum_{k=0}^{N-1}\rho_k}.
$$

In particular $h_0=1$ and $h_N=0$: a hit at time zero counts. If the ratio
$r=\lambda_j/\mu_j$ is constant, the complementary probability of hitting
$N$ first is $(1-r^{-i})/(1-r^{-N})$ for $r\ne1$ and $i/N$ for $r=1$.

## Proof

**Which event does the jump chain record?** Write $Y_n$ for the successive
states, $T_0=0$ for the initial time and $T_n$ for their arrival times. At an
interior state $j$, the total exit rate is $q_j=\lambda_j+\mu_j$. The jump
matrix divides each off-diagonal rate by $q_j$, so the next step is up or
down with respective probabilities

$$ a_j=\lambda_j/q_j,\qquad b_j=\mu_j/q_j. $$

Conditional on the visited state, the holding time is $E_n/q_j$, where the
$E_n$ are independent unit exponentials, independent of the jump choices.
At a zero-rate state the holding time is infinite. Almost surely every
finite holding time is strictly positive. There is no explosion: take
$C>0$ greater than every exit rate, including the boundary rates. On an
infinite sequence of jumps, $T_n\ge C^{-1}\sum_{k<n} E_k\to\infty$ almost
surely by the law of large numbers. A state with an infinite hold ends the
sequence of actual jumps instead.

Let $K=\inf\{n\ge0:Y_n\in\{0,N\}\}$. Stop the jump chain at $K$ by
repeating $Y_K$ thereafter; its matrix $P$ has the above interior rows and
identity rows at both endpoints (set $a_0=b_0=a_N=b_N=0$). This changes no
state or clock up to the first boundary arrival. Indeed, on the full-measure
paths just described, $X_t=Y_n$ on $[T_n,T_{n+1})$. If $K<\infty$, all
$K$ preceding holds are finite interior holds; the first boundary visit is
at $T_K$ itself and its state is $Y_K$. The other endpoint cannot be hit
at that time or immediately after it, since the hold at $Y_K$ is positive
or infinite. If $K=\infty$, non-explosion and the same intervals exclude
any boundary visit at finite time. Thus $\{\tau_0<\tau_N\}$ is exactly
$\{K<\infty,\ Y_K=0\}$ on these paths, even if the original chain later
leaves $0$; likewise for $N$. For a boundary start $K=T_0=0$. When $N=1$
these are the only starts, $S(0)=0$, $S(1)=1$, and the formula follows
without any interior rates.

**A boundary is reached.** For $N\ge2$, a chain at $j$ can reach $0$ by
$j$ consecutive downward steps, of probability $\prod_{m=1}^j b_m$. The
minimum $\delta$ of these products over $1\le j<N$ is positive. Conditional
on survival up to step $k(N-1)$, the Markov property gives a chance at
least $\delta$ of hitting a boundary in the next $N-1$ steps, whatever the
current interior state. Iteration gives
$\mathbb P_i(K>k(N-1))\le(1-\delta)^k$, hence $K<\infty$ almost surely.
In particular the two first-hit events exhaust probability one. For the
*stopped* matrix, $(P^n)_{iN}=\mathbb P_i(K\le n,\ Y_K=N)$ increases to
the upper-exit probability, not the lower one. No such identification of
occupancy after $n$ steps is needed for the original, unstopped endpoints.

**Solve the boundary equation.** Apply the finite-chain absorption equation
with absorbing set $A=\{0,N\}$ and target $B=\{0\}$. Conditioning on the
first step gives $h_j=a_jh_{j+1}+b_jh_{j-1}$ in the interior, with
$h_0=1,h_N=0$.
Writing $d_k=h_{k+1}-h_k$ for $0\le k<N$, this is
$\lambda_j d_j=\mu_j d_{j-1}$. Hence $d_k=\rho_k d_0$ and
$-1=h_N-h_0=d_0 S(N)$. Since $S(N)\ge\rho_0=1$, this determines every
increment uniquely. Summing up to $i$ gives $h_i=1-S(i)/S(N)$, including
the empty sums at the endpoints. Conversely its increments
$-\rho_k/S(N)$ satisfy the equation, so $S(i)/S(N)$ is the complementary
upper-exit probability and the limit of the stopped matrix entries above.

For a constant ratio $r$, $\rho_k=r^{-k}$; dividing the geometric sums
$S(i)$ and $S(N)$ gives the stated upper-exit formula. As $r\to1$ the
finite sums tend to $i$ and $N$, giving $h_i=(N-i)/N$ also when the birth
and death rates agree at each state. More generally, multiplying both rates
at $j$ by any finite $c_j>0$ keeps $a_j,b_j$ fixed: using the same jumps
and unit clocks divides the hold at $j$ by $c_j$ but leaves the first
boundary unchanged.

For example, take $N=3$ and $(\lambda_1,\mu_1)=(2,1)$,
$(\lambda_2,\mu_2)=(3,1)$. The weights are $1,1/2,1/6$, giving
$(h_1,h_2)=(2/5,1/10)$. Directly the two lower-exit equations are
$3h_1=1+2h_2$ and $4h_2=h_1$. The upper exits are instead $3/5$ and
$9/10$; neither pair changes if the two clocks are rescaled differently.

## Depends on

- [Finite continuous-time path](../finite-continuous-time-markov-chains-as-path-pro/ctmc-path.md)
- [Law of the driving step sequence](../finite-continuous-time-markov-chains-as-path-pro/ctmc-input-measure.md)
- [Hitting time of a continuous-time Markov chain](ctmc-hitting-time.md)

## Proof depends on

- [Jump matrix of a rate matrix](../finite-continuous-time-markov-chains-as-path-pro/ctmc-jump-matrix.md)
- [Holding times](../finite-continuous-time-markov-chains-as-path-pro/ctmc-holding-time.md)
- [Path value between consecutive jump times](../finite-continuous-time-markov-chains-as-path-pro/ctmc-path-eq-of-mem.md)
- [Non-explosion on a finite state space](../finite-continuous-time-markov-chains-as-path-pro/ae-tendsto-ctmc-jump-time.md)
- [Finite-chain absorption equations](../../finite-markov-chains/absorption-probabilities-and-mean-absorption-tim.md)

## Expansion

The source comparison is with exit at either end of a finite interval.
Distinguish the discrete upper-exit result from the continuous-time
lower-exit event: the latter uses the holding-interval convention and
almost-sure arrival at one endpoint before taking the complement.

## Sources

- R. Durrett, *Probability: Theory and Examples*, 5th edition (2019), [Example 5.3.9 and Theorem 5.3.10](https://services.math.duke.edu/~rtd/PTE/PTE5_011119.pdf) (discrete-time references).
- [The law of a finite jump prefix](https://github.com/facebookresearch/atlas-lean/blob/9fedca55140c7b5d81d65447c88d1931a70cc0b9/MathlibExt/Probability/Process/ContinuousTimeMarkovChain/JumpChainLaw.lean#L142): `ProbabilityTheory.ctmcInputMeasure_ctmcJumpPrefix_eq` identifies its law with that of the discrete chain with the jump matrix.
- [Ratio products and scale](https://github.com/facebookresearch/atlas-lean/blob/9fedca55140c7b5d81d65447c88d1931a70cc0b9/MathlibExt/Probability/MarkovChain/BirthDeathAbsorption.lean#L77-L101) and [the discrete upper-exit limit](https://github.com/facebookresearch/atlas-lean/blob/9fedca55140c7b5d81d65447c88d1931a70cc0b9/MathlibExt/Probability/MarkovChain/BirthDeathAbsorption.lean#L655-L687): `MathlibExt.Probability.BirthDeathChain.tendsto_pow_apply_last` gives $(P^n)_{iN}\to S(i)/S(N)$ for the matrix of `prob a b N`, without assuming certain absorption. This is a matrix-power limit, not an identity for continuous-time paths.
