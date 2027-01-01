# First entrance into a set of a finite continuous-time chain

Let $Q$ be a rate matrix on a finite set $R\sqcup T$ with $R\ne\varnothing$.
Write $Q_{UV}$ for the block with rows in $U$ and columns in $V$. For the chain
$X$ with generator $Q$, let $H_R=\inf\{s\ge 0:X_s\in R\}$, with $\inf\varnothing=\infty$.
Write $\mathbb P_y$ and $\mathbb E_y$ for probability and expectation starting at $y$.
The states in $R$ need not be absorbing.

The matrix $-Q_{TT}$ is invertible if and only if $\mathbb P_y(H_R<\infty)=1$
for every $y\in T$. In that case $B=(-Q_{TT})^{-1}$ is entrywise nonnegative,
and the entrance probabilities and mean entrance times are

$$A(y,h):=\mathbb P_y(H_R<\infty,\ X_{H_R}=h)=(B Q_{TR})(y,h),\qquad
m(y):=\mathbb E_y H_R=\sum_{z\in T}B(y,z)$$

for $y\in T$ and $h\in R$. Each row of $A$ sums to one. For $T=\varnothing$
the empty square matrix is invertible and there are no entrance rows to evaluate.

## Depends on

- [Rate matrix](../../../../Probability/markov-chains/finite-continuous-time-markov-chains/rate-matrices-of-finite-continuous-time-markov-c/is-rate-matrix.md)
- [Path of a continuous-time Markov chain](../../../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/ctmc-path.md)
- [Law of the driving steps](../../../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/ctmc-input-measure.md)
- [Hitting time](../../../../Probability/markov-chains/finite-continuous-time-markov-chains/hitting-times-of-finite-continuous-time-markov-c/ctmc-hitting-time.md)

## Proof depends on

- [Invertible blocks of a rate matrix and reachability](../../../../Probability/markov-chains/finite-continuous-time-markov-chains/rate-matrices-of-finite-continuous-time-markov-c/invertible-blocks-and-reachability.md), for the inverse and its signs
- [Almost sure entrance into a set and reachability](../../../../Probability/markov-chains/finite-continuous-time-markov-chains/hitting-times-of-finite-continuous-time-markov-c/almost-sure-entrance-and-reachability.md), for the criterion, with states of zero exit rate included
- [First-step equation for the entrance location](../../../../Probability/markov-chains/finite-continuous-time-markov-chains/hitting-times-of-finite-continuous-time-markov-c/first-step-equation-for-the-entrance-location.md), for the boundary problem of the entrance location
- [Backward equations for the mean hitting time](../../../../Probability/markov-chains/finite-continuous-time-markov-chains/hitting-times-of-finite-continuous-time-markov-c/ctmc-hitting-time-backward.md), for the boundary problem of the mean time

## Expansion

The criterion and the two boundary problems have pages of their own. It remains to compare the formulas for $A$ and $m$ with a published account of absorbing continuous-time chains.

## Sources

- J. R. Norris, *Markov Chains*, Cambridge Series in Statistical and Probabilistic Mathematics 2, Cambridge University Press, 1997, Section 3.3: background, for hitting probabilities and mean hitting times.
- Derived here. The path and hitting-time conventions are those of ATLAS,
  `ProbabilityTheory.ctmcPath`, `ProbabilityTheory.ctmcInputMeasure` and
  `ProbabilityTheory.ctmcHittingTime`.
