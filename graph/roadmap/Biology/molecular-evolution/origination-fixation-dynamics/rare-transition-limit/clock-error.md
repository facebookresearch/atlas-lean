# Excursion counts and the error from deleting time outside a set

Let $X$ be a continuous-time Markov chain with rate matrix $Q$ on a finite set
$R\sqcup T$, started at $g_0\in R$. Suppose $-Q_{TT}$ is invertible. Let $C$
be the occupation clock of $R$ and $Z$ the trace on $R$, using the inverse
$\inf\{s\ge 0:C(s)>v\}$ at trace time $v$. For $u\ge 0$ write

- $N(u)$ for the number of jumps from $R$ to $T$ by time $u$, including the start of any unfinished excursion;
- $D(u)=u-C(u)$ for the time spent in $T$ by time $u$;
- $L_u$ for the last state of $R$ visited by time $u$: it equals $X_u$ in $R$ and retains the state just before departure throughout an excursion in $T$.

Let $H_R$ denote the first hitting time of $R$. Set

$$b=\max_{g\in R}\sum_{y\in T} Q(g,y),\qquad
k=\max_{g\in R}(-Q(g,g)),\qquad M=\max_{y\in T}\mathbb E_y H_R,$$

where $\mathbb E_y$ starts the chain at $y$ and $M=0$ for $T=\varnothing$.
For every $u\ge 0$ and $d>0$, under the common path law starting at $g_0$,

$$\mathbb E N(u)\le bu,\qquad \mathbb E D(u)\le Mbu,\qquad
\mathbb P(L_u\ne Z_u)\le \frac{Mbu}{d}+k\min\{u,d\}.$$

The comparison uses the same numerical time $u$ on the two clocks. When
$T=\varnothing$, both $N$ and $D$ vanish and the two observations agree almost surely.

## Depends on

- [First entrance into a set of a finite continuous-time chain](first-entrance.md)
- [Schur-complement generator of an occupation-time trace](trace-generator.md)
- [Rate matrix](../../../../Probability/markov-chains/finite-continuous-time-markov-chains/rate-matrices-of-finite-continuous-time-markov-c/is-rate-matrix.md)
- [Law of the driving steps](../../../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/ctmc-input-measure.md)
- [Number of jumps from one state to another](../../../../Probability/markov-chains/finite-continuous-time-markov-chains/markov-jump-counts-and-markov-rewards/ctmc-jump-count.md)
- [Time spent in a state](../../../../Probability/markov-chains/finite-continuous-time-markov-chains/markov-jump-counts-and-markov-rewards/ctmc-occupation-time.md)
- [Path of a continuous-time Markov chain](../../../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/ctmc-path.md)
- [Hitting time](../../../../Probability/markov-chains/finite-continuous-time-markov-chains/hitting-times-of-finite-continuous-time-markov-c/ctmc-hitting-time.md)

## Proof depends on

- [Expected jumps and occupation time with a specified end state](../../../../Probability/markov-chains/finite-continuous-time-markov-chains/markov-jump-counts-and-markov-rewards/expectation-ctmc-jump-count-ctmc-occupat.md)
- [Transition function of a rate matrix is stochastic](../../../../Probability/markov-chains/finite-continuous-time-markov-chains/the-transition-semigroup-of-a-finite-continuous/ctmc-transition-mem-row-stochastic.md)
- [Strong Markov property at jump times](../../../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/ctmc-input-measure-ctmc-path-jump-time-a.md)
- [Measurability of the jump chain](../../../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/measurable-ctmc-jump-chain.md)
- [Measurability of jump times](../../../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/measurable-ctmc-jump-time.md)
- [Non-explosion](../../../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/ae-tendsto-ctmc-jump-time.md)
- [Markov's inequality](../../../../Probability/stochastic-calculus/realized-quadratic-variation-from-predictable-qu/measure-ge-le-of-real-integral-div.md)
- [Countable subadditivity of a measure](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure-i-union-le.md)

## Expansion

Distinguish excursion starts from completed excursions. Specify the path comparison
also when the observation lies inside an excursion and the trace already records
its return state.

## Sources

- Derived here. ATLAS `ProbabilityTheory.ctmcJumpCount` and
  `ProbabilityTheory.ctmcOccupationTime` supply the counting and time conventions.
