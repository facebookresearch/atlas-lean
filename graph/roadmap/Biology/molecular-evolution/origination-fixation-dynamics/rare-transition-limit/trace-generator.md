# Schur-complement generator of an occupation-time trace

Let $X$ be a continuous-time Markov chain with rate matrix $Q$ on a finite set
$R\sqcup T$, with $R\ne\varnothing$. For subsets $U,V$ write $Q_{UV}$ for the
block with rows in $U$ and columns in $V$. Assume $-Q_{TT}$ is invertible. Let $A$
be the matrix of first-entrance probabilities into $R$ from $T$. Define the clock,
its right-continuous inverse and the trace by

$$C(u)=\int_0^u \mathbf 1_{\{X_s\in R\}}\,ds,\qquad
\tau(v)=\inf\{u\ge 0:C(u)>v\},\qquad Z_v=X_{\tau(v)}.$$

Here $u,v\ge 0$, $\inf\varnothing=\infty$, and the trace takes a fixed value in
$R$ if the inverse is infinite or the selected state is outside $R$. At a clock
value shared by departure into $T$ and return to $R$, the trace records the return state.

From every starting state, almost surely $C(u)\to\infty$ as $u\to\infty$ and
$X_{\tau(v)}\in R$ for every $v\ge 0$. The trace is a continuous-time Markov
chain on $R$ with rate matrix

$$S=Q_{RR}+Q_{RT}(-Q_{TT})^{-1}Q_{TR}.$$

Starting $X$ at $g\in R$ gives $Z_0=g$ almost surely; starting at $y\in T$ gives
$Z_0$ law $A(y,\cdot)$. For $T=\varnothing$, $Z=X$ and $S=Q$.

## Depends on

- [First entrance into a set of a finite continuous-time chain](first-entrance.md)
- [Rate matrix](../../../../Probability/markov-chains/finite-continuous-time-markov-chains/rate-matrices-of-finite-continuous-time-markov-c/is-rate-matrix.md)
- [Path of a continuous-time Markov chain](../../../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/ctmc-path.md)
- [Law of the driving steps](../../../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/ctmc-input-measure.md)
- [Time spent in a state](../../../../Probability/markov-chains/finite-continuous-time-markov-chains/markov-jump-counts-and-markov-rewards/ctmc-occupation-time.md)

## Proof depends on

- [Jump matrix](../../../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/ctmc-jump-matrix.md)
- [Law of one step](../../../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/ctmc-step-measure.md)
- [Holding times](../../../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/ctmc-holding-time.md)
- [Joint measurability of the path in time and steps](../../../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/measurable-ctmc-path-uncurry.md)
- [Non-explosion](../../../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/ae-tendsto-ctmc-jump-time.md)
- [Strong Markov property at jump times](../../../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/ctmc-input-measure-ctmc-path-jump-time-a.md)

## Expansion

Specify the inverse clock at flat intervals and the joint law of the time and
destination of the next change of trace state. Include excursions back to the
same state and trace states from which no change is possible.

## Sources

- Derived here. ATLAS `ProbabilityTheory.ctmcOccupationTime` supplies the
  state occupation convention; the inverse clock above specifies which end
  of an excursion to record.
