# A three-state dependency model of constructive neutral evolution

Consider a continuous-time Markov chain with states $0$ (self-sufficient,
no partner interaction), $1$ (self-sufficient, gratuitous interaction), and
$2$ (dependent on the partner). Specify the rate matrix

$$Q=\begin{pmatrix}-a&a&0\\b&-(b+c)&c\\0&d&-d\end{pmatrix}.$$

These rates are model parameters. In an ideal origin-fixation
interpretation, neutral substitution rates can equal mutation rates after
mutation supply and neutral fixation cancel; that interpretation does not
itself prove a weak-mutation limit or fix a population clock.
The direct loss of the required interaction, $2\to0$, is inaccessible by
assumption. If $a,b,c,d>0$, the unique stationary probability vector is

$$\pi=\frac{(bd,ad,ac)}{bd+ad+ac},\qquad
 \frac{\pi_2}{\pi_0+\pi_1}=\frac{ac}{d(a+b)}.$$

In particular the odds also depend on $a/(a+b)$: a large $c/d$ alone
does not guarantee large odds if access to the interaction is very rare.
For $d=0$, $a,c>0$ and $b\ge0$, state2 is absorbing and is reached almost
surely from every state. Its mean hitting times are
$h_0=(a+b+c)/(ac)$, $h_1=(a+b)/(ac)$ and $h_2=0$.
For $d>0$, a visit to state2 lasts mean time $1/d$ and ends almost surely;
small positive reversal rate is not an inaccessible reversal.

## Depends on

- [Finite-state continuous-time Markov path](../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/ctmc-path.md)
- [Rate matrix](../../Probability/markov-chains/finite-continuous-time-markov-chains/rate-matrices-of-finite-continuous-time-markov-c/is-rate-matrix.md)
- [Transition semigroup of a continuous-time Markov chain](../../Probability/markov-chains/finite-continuous-time-markov-chains/the-transition-semigroup-of-a-finite-continuous/ctmc-transition.md)
- [Law of the driving step sequence of a Markov chain](../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/ctmc-input-measure.md)
- [Holding times of a continuous-time Markov chain](../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/ctmc-holding-time.md)
- [Hitting time of a continuous-time Markov chain](../../Probability/markov-chains/finite-continuous-time-markov-chains/hitting-times-of-finite-continuous-time-markov-c/ctmc-hitting-time.md)

## Proof depends on

- [Detailed balance implies semigroup invariance](../../Probability/markov-chains/finite-continuous-time-markov-chains/stationarity-and-detailed-balance-for-finite-con/vec-mul-ctmc-transition.md)
- [Detailed balance](../../Probability/markov-chains/finite-continuous-time-markov-chains/stationarity-and-detailed-balance-for-finite-con/is-detailed-balance.md)
- [Stationary law of a finite birth–death chain](../../Probability/markov-chains/birth-death-processes/stationary-law-of-a-finite-birth-death-chain.md)
- [Non-explosion](../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/ae-tendsto-ctmc-jump-time.md)
- [Invariant laws and positive recurrence for countable continuous-time chains](../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/positive-recurrence-and-invariance-for-countable-ctmcs.md)
- [Jump matrix of a rate matrix](../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/ctmc-jump-matrix.md)
- [Law of one step of the chain construction](../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/ctmc-step-measure.md)
- [Transition probabilities of the constructed chain](../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/ctmc-input-measure-real-ctmc-path-eq.md)
- [Chapman–Kolmogorov equation for the transition semigroup](../../Probability/markov-chains/finite-continuous-time-markov-chains/the-transition-semigroup-of-a-finite-continuous/ctmc-transition-add.md)
- [Doeblin's argument](../../Probability/markov-chains/mixing-times-and-card-shuffling/convergence-theorem-for-finite-markov-chains/tv-dist-pow-le-of-minorization.md)
- [Total-variation convergence to equilibrium for countable continuous-time chains](../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/total-variation-convergence-for-countable-ctmcs.md)
- [Mean hitting time, first-step equation](../../Probability/markov-chains/finite-continuous-time-markov-chains/hitting-times-of-finite-continuous-time-markov-c/lintegral-ctmc-hitting-time.md)
- [Backward equations for the mean hitting time](../../Probability/markov-chains/finite-continuous-time-markov-chains/hitting-times-of-finite-continuous-time-markov-c/ctmc-hitting-time-backward.md)
- [Mean of the exponential law](../../Probability/distributions/continuous/exponential-laws-hypoexponential-sums-competing-clocks/exponential-distribution/integral-id-exp-measure.md)
- [Expected origin flux of eventual neutral fixers](neutral-substitution-expected-eventual-fixer-ori.md)

## Expansion

The proposed weights satisfy $\pi_0a=\pi_1b$ and $\pi_1c=\pi_2d$.
Conversely, the first and last coordinates of $\pi Q=0$ force those
relations, and normalization gives uniqueness. The directed path graph is
irreducible for positive rates. At any fixed positive time every entry
of its transition matrix is positive: the event of following the at-most-two
required jumps and no others has positive probability. A common positive
minorization then contracts differences of probability rows, proving
convergence to the stationary law.
When $d=0$, every visit to state1 has independent conditional probability
$c/(b+c)>0$ of jumping to state2, and state0 returns to1 at positive rate.
Thus absorption is almost sure. First-step conditioning gives
$h_0=1/a+h_1$ and $h_1=1/(b+c)+b h_0/(b+c)$, hence the finite means.
The return $2\to1$ regains self-sufficiency; it is not the lethal direct
loss $2\to0$, whose rate remains zero.

## Sources

- A. Stoltzfus, "Constructive neutral evolution: exploring evolutionary theory's curious disconnect", Biology Direct 7 (2012), 35, <https://doi.org/10.1186/1745-6150-7-35>, excess-capacity, duplication and splicing discussions. The three-state chain and its rates are an explicit derived model, not a claim that all constructive neutral evolution has these rates or is irreversible.
