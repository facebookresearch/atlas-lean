# Rare-transition limit for the last visit and the trace

Let $Q_0$ be a rate matrix on a finite set $R\sqcup T$, with $R\ne\varnothing$.
All rows of $Q_0$ on $R$ vanish, and from every $y\in T$ its chain is absorbed
in $R$ almost surely. Let $Q_1$ be a real matrix with zero row sums such that
$Q(\varepsilon)=Q_0+\varepsilon Q_1$ is a rate matrix for every
$0<\varepsilon\le\varepsilon_1$, for some $\varepsilon_1>0$. There is no
separate sign assumption on the off-diagonal entries of $Q_1$ in rows of $T$.

Fix $g_0\in R$ and choose $\varepsilon_0\in(0,\varepsilon_1]$ as in
[stability of the scaled trace generator](scaled-generator.md). For
$0<\varepsilon\le\varepsilon_0$, let $X^\varepsilon$ be the chain with generator
$Q(\varepsilon)$ started at $g_0$. Write
$L^\varepsilon_u$ for the most recently visited state of $R$ up to and including
physical time $u$, held at the departure state during an excursion. Let
$C_\varepsilon(u)$ be time spent in $R$ by $u$, and let

$$Z^\varepsilon_v=X^\varepsilon_{\inf\{u\ge 0:C_\varepsilon(u)>v\}}$$

be the trace, with its return-state convention. Write $N_\varepsilon(u)$ for the
number of excursions from $R$ into $T$ begun by $u$.

For every fixed $t\ge 0$ the counts $N_\varepsilon(t/\varepsilon)$ are tight
uniformly over $0<\varepsilon\le\varepsilon_0$, and as $\varepsilon\downarrow0$,

$$\varepsilon\big(t/\varepsilon-C_\varepsilon(t/\varepsilon)\big)
\longrightarrow 0\quad\text{in probability}.$$

Both $(L^\varepsilon_{t/\varepsilon})_{t\ge 0}$ and
$(Z^\varepsilon_{t/\varepsilon})_{t\ge 0}$ converge in finite-dimensional
distributions to the continuous-time chain started at $g_0$ with generator

$$\bar q=Q_{1,RR}+Q_{1,RT}A,\qquad
A(y,h)=\mathbb P_y^{Q_0}(\text{absorption at }h)\quad(y\in T,\ h\in R).$$

Here subscripts after the comma specify row and column sets. More precisely,
for $Y^\varepsilon=L^\varepsilon$ or $Z^\varepsilon$, every $n\ge 1$,
$0=t_0\le t_1\le\cdots\le t_n$ and $g_1,\ldots,g_n\in R$,

$$\lim_{\varepsilon\downarrow0}
\mathbb P\big(Y^\varepsilon_{t_i/\varepsilon}=g_i\text{ for all }1\le i\le n\big)
=\prod_{i=1}^n \big(e^{(t_i-t_{i-1})\bar q}\big)(g_{i-1},g_i).$$

If $T=\varnothing$, both clocks agree, no excursions occur and $\bar q=Q_{1,RR}$.

## Depends on

- [First entrance into a set of a finite continuous-time chain](first-entrance.md)
- [Schur-complement generator of an occupation-time trace](trace-generator.md)
- [Stability of the scaled trace generator under rare exits](scaled-generator.md)
- [Excursion counts and the error from deleting time outside a set](clock-error.md)
- [Rate matrix](../../../../Probability/markov-chains/finite-continuous-time-markov-chains/rate-matrices-of-finite-continuous-time-markov-c/is-rate-matrix.md)
- [Path of a continuous-time Markov chain](../../../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/ctmc-path.md)
- [Law of the driving steps](../../../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/ctmc-input-measure.md)
- [Transition semigroup](../../../../Probability/markov-chains/finite-continuous-time-markov-chains/the-transition-semigroup-of-a-finite-continuous/ctmc-transition.md)

## Proof depends on

- [Finite-dimensional distributions of a finite continuous-time chain](../../../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/ctmc-input-measure-real-ctmc-path-fdd.md)
- [Rescaling the generator rescales time](../../../../Probability/markov-chains/finite-continuous-time-markov-chains/the-transition-semigroup-of-a-finite-continuous/ctmc-transition-smul.md)
- [Markov's inequality](../../../../Probability/stochastic-calculus/realized-quadratic-variation-from-predictable-qu/measure-ge-le-of-real-integral-div.md)
- [Countable subadditivity of a measure](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure-i-union-le.md)

## Expansion

Separate convergence of the trace laws from agreement of the two observations
at finitely many deterministic times. Include repeated times and time zero;
no convergence of whole paths is asserted.

## Sources

- Derived here. ATLAS `ProbabilityTheory.ctmcPath` and
  `ProbabilityTheory.ctmcTransition` supply the path and semigroup conventions.
