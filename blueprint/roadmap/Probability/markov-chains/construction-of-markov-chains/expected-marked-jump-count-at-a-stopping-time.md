# Expected marked ring count at a stopping time

Use the [Poisson-clock construction](poissonized-markov-chain-semigroup.md) with kernel $K$, rate $c$, ring times $T_j$ and observed filtration $(\mathcal F_t)$. For Borel $A\subseteq S\times S$, count all rings with a marked pair in $A$, allowing self-transitions:

$$N_A(t)=\#\{j\geq 1:T_j\leq t,\ (Y_{j-1},Y_j)\in A\}.$$

For every $\mathcal F$-stopping time $\tau$ with $\mathbb E\tau<\infty$,

$$\mathbb E N_A(\tau)=\mathbb E\int_0^\tau c\,K(X_{s-},A_{X_{s-}})\,ds,\qquad A_x=\{y:(x,y)\in A\}.$$

The same integral can use $X_s$ instead of $X_{s-}$, since the clock has only countably many rings. Taking $A$ inside the Borel off-diagonal counts only genuine changes of state.

## Depends on

- [Semigroup and generator of a Markov chain on a Poisson clock](poissonized-markov-chain-semigroup.md)
- [Filtrations and stopping times](../../martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md)

## Proof depends on

- [Optional stopping for martingales at two bounded stopping times](../../martingales/optional-stopping-theorem/expected-stopped-value-eq.md), applied on a discrete time grid.

## Proof

Set $g(x)=K(x,A_x)$. The section map $g$ is Borel measurable: this holds for measurable rectangles and extends to Borel $A$ by a monotone class argument. We derive the compensator directly from the clock and the chain.

In the interval $(u,u+h]$ let $J=N_{u+h}-N_u$. Conditional on $\mathcal F_u$, $J$ has a Poisson law of mean $ch$. If there is exactly one ring, its marked pair has conditional law $\delta_{X_u}\otimes K(X_u,\cdot)$, by independence of the clock and the chain and the discrete Markov property. Thus the one-ring contribution to $\mathbb E[N_A(u+h)-N_A(u)\mid\mathcal F_u]$ is $ch e^{-ch} g(X_u)$. The contribution from $J\geq 2$ is between zero and $\mathbb E[J\mathbf 1_{\{J\geq2\}}]=ch(1-e^{-ch})$. Since $0\leq g\leq 1$, this proves

$$\bigl|\mathbb E[N_A(u+h)-N_A(u)\mid\mathcal F_u]-ch g(X_u)\bigr|\leq c^2h^2.$$

Fix $u<v$ and an event $H\in\mathcal F_u$. Subdivide $[u,v]$ into $n$ equal intervals of length $h=(v-u)/n$ and apply the estimate to each interval, testing against $\mathbf 1_H$. The accumulated error is at most $c^2(v-u)h$. The left-endpoint sums for $c g(X_s)$ converge to $\int_u^v c g(X_{s-})\,ds$: each path has finitely many rings on $[u,v]$, and values at the rings do not affect the integral. The sums are bounded by $c(v-u)$, so dominated convergence gives the same equality of expectations with the integral.

Consequently $M_t=N_A(t)-\int_0^t c g(X_{s-})\,ds$ is a càdlàg martingale: the tested equalities give $\mathbb E[M_v-M_u\mid\mathcal F_u]=0$, and on each finite horizon $m$ its absolute value is at most $N_m+cm$, which is integrable. For a positive integer $m$, round $\tau\wedge m$ up to the next dyadic grid point with spacing $2^{-k}$. This is a bounded stopping time for the sampled filtration, so discrete optional stopping gives mean zero for the sampled stopped value of $M$. The rounded times decrease to $\tau\wedge m$; right continuity and the same integrable bound give $\mathbb E M_{\tau\wedge m}=0$ by dominated convergence. Finally, both the ring count and the nonnegative integral increase to their stopped values at $\tau$. Monotone convergence gives the identity, with a finite right-hand side bounded by $c\,\mathbb E\tau$.

## Example

If $S$ consists of one point and $K$ is the identity, the off-diagonal count is zero. For $A=S\times S$ every ring is counted, and the stopped expected count is $c\,\mathbb E\tau$.

## Sources

- M. Jacobsen, *Point Process Theory and Applications: Marked Point and Piecewise Deterministic Processes*, Birkhäuser, 2006, [Chapter 4, “Compensators and Martingales”](https://link.springer.com/chapter/10.1007/0-8176-4463-6_4), Proposition 4.4.1(b)(i), equation (4.63), for the general marked intensity formula. The grid estimate above proves the needed compensator directly for a Poisson clock, and the stopping argument then gives the stated identity.
