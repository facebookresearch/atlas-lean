# Expected marked ring count at a stopping time

Use the [Poisson-clock construction](poissonized-markov-chain-semigroup.md) with kernel $K$, rate $c$, ring times $T_j$ and observed filtration $(\mathcal F_t)$. For Borel $A\subseteq S\times S$, count all rings with a marked pair in $A$, allowing self-transitions:

$$N_A(t)=\#\{j\geq 1:T_j\leq t,\ (Y_{j-1},Y_j)\in A\}.$$

For every $\mathcal F$-stopping time $\tau$ with $\mathbb E\tau<\infty$,

$$\mathbb E N_A(\tau)=\mathbb E\int_0^\tau c\,K(X_{s-},A_{X_{s-}})\,ds,\qquad A_x=\{y:(x,y)\in A\}.$$

The same integral can use $X_s$ instead of $X_{s-}$, since the clock has only countably many rings. Taking $A$ inside the Borel off-diagonal counts only genuine changes of state.

## Depends on

- [Semigroup and generator of a Markov chain on a Poisson clock](poissonized-markov-chain-semigroup.md)

## Proof depends on

- [Optional stopping for martingales at two bounded stopping times](../../martingales/optional-stopping-theorem/expected-stopped-value-eq.md), applied on a discrete time grid.

## Proof

The conditional hazard of the next ring is $c$. Immediately before a ring at time $s$, with $X_{s-}=x$, the conditional mark law of the pair of states is $\delta_x\otimes K(x,\cdot)$: the first state is already known, and the independent clock conveys no information about the next step of the chain. The marked-point-process intensity formula therefore gives predictable rate $c\,K(X_{s-},A_{X_{s-}})$ for the selected rings. The section map $x\mapsto K(x,A_x)$ is measurable: this holds on rectangles and extends to all Borel $A$ by the monotone class theorem.

Write $M_t=N_A(t)-\int_0^t c\,K(X_{s-},A_{X_{s-}})\,ds$. Testing the compensator identity over $(u,v]$ against the indicator of any event in $\mathcal F_u$ gives $\mathbb E[M_v-M_u\mid\mathcal F_u]=0$. Thus $M$ is a càdlàg martingale: on each finite horizon $m$ its absolute value is at most $N_m+cm$, which is integrable. For a positive integer $m$, round $\tau\wedge m$ up to the next dyadic grid point with spacing $2^{-k}$. This is a bounded stopping time for the sampled filtration, so discrete optional stopping gives mean zero for the sampled stopped value of $M$. The rounded times decrease to $\tau\wedge m$; right continuity and the same integrable bound give $\mathbb E M_{\tau\wedge m}=0$ by dominated convergence. Finally, both the ring count and the nonnegative integral increase to their stopped values at $\tau$. Monotone convergence gives the identity, with a finite right-hand side bounded by $c\,\mathbb E\tau$.

## Example

If $S$ consists of one point and $K$ is the identity, the off-diagonal count is zero. For $A=S\times S$ every ring is counted, and the stopped expected count is $c\,\mathbb E\tau$.

## Sources

- M. Jacobsen, *Point Process Theory and Applications: Marked Point and Piecewise Deterministic Processes*, Birkhäuser, 2006, Sections 4.3–4.4, especially Proposition 4.4.1(b)(i), equation (4.63) (marked intensity as the conditional hazard times the conditional mark kernel).
