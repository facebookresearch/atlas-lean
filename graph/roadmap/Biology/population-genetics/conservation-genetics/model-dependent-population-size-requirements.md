# A heterozygosity-retention threshold depends on loss tolerance and horizon

Take the neutral Wright-Fisher chain with an integer $M\ge2$ gene copies
and fixed initial count $i$ with $0<i<M$. Let
$H(j)=2(j/M)(1-j/M)$, so $H(i)>0$. For an integer horizon $T\ge1$ and
$0<\delta<1$, the [geometric-decay identity](../wright-fisher-markov-chain/sum-mat-pow-mul-heterozygosity.md)
gives

$$\frac{\mathbb E_i H(X_T)}{H(i)}=(1-1/M)^T.$$

Therefore retention of at least $1-\delta$ of the initial heterozygosity in
expectation is equivalent to

$$M\ge A(T,\delta):=\frac{1}{1-(1-\delta)^{1/T}}.$$

For integer copy counts the least allowed count is $\lceil A(T,\delta)\rceil$.
The statement is about expected heterozygosity, not the probability of
retaining every allele. A monomorphic initial state has $H(i)=0$, so its
retention ratio is undefined; at $T=0$ the ratio is one and this positive-
horizon threshold formula is not used.

For fixed $\delta$, as $T\to\infty$ through positive integers,

$$\frac{A(T,\delta)}{T}\longrightarrow
 \frac{1}{\log(1/(1-\delta))}.$$

For $\delta=0.1$ the coefficient is approximately $9.49122$.
For fixed positive $T$, $A(T,\delta)\sim T/\delta$ as $\delta\downarrow0$.
Here $M$ counts gene copies, not diploid individuals: under an exact diploid
model with $M=2N$, the threshold for integer $N$ is
$\lceil A(T,\delta)/2\rceil$. This criterion yields no universal
horizon-independent 50/500-style population-size rule.

## Depends on

- [Finite-state Markov chain](../../../Probability/markov-chains/stationary-laws-reversibility-and-absorption-in-finite-chains/finite-markov-chains/is-finite-markov-chain.md) — the process $(X_t)_{t\ge0}$.
- [Neutral Wright–Fisher transition matrix](../wright-fisher-markov-chain/wright-fisher.md) — the one-generation sampling law.
- [Heterozygosity of a Wright–Fisher state](../wright-fisher-markov-chain/heterozygosity.md)
- [Real powers](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers/rpow.md) — the positive root $(1-\delta)^{1/T}$.

## Proof depends on

- [Law of a finite Markov chain at a fixed time](../../../Probability/markov-chains/stationary-laws-reversibility-and-absorption-in-finite-chains/absorption-probabilities-of-finite-markov-chains/measure-real-eq-mat-pow.md) — the distribution of $X_T$ from state $i$.
- [Geometric decay of heterozygosity](../wright-fisher-markov-chain/sum-mat-pow-mul-heterozygosity.md) — the expected value of $H(X_T)$.
- [Real powers with natural exponents](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers/rpow-nat-cast.md) — agreement with the integer power in the decay factor.
- [Positivity of real powers](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers/rpow-pos-of-pos.md) — the lower bound $0<(1-\delta)^{1/T}$.
- [Real powers below one](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers/rpow-lt-one.md) — positivity of the denominator of $A(T,\delta)$.
- [Asymptotics of $1/(1-e^{-1/x})$ as $x\to\infty$](../../../Analysis/special-functions/elementary-transcendental-functions/maximum-of-x-e-x-and-small-argument-asymptotics/is-equivalent-div-one-sub-exp-neg-div-at.md) — the common estimate for both limits.
- [Two-sided bound for $\log(1-x)$](../../../Analysis/inequalities/logarithmic-inequalities/elementary-bounds-for-exponentials-and-logarithm/log-one-sub-bounds.md) — the size of $-\log(1-\delta)$ for small losses.

## Expansion

- The root comparison $x^{1/t}\le y\iff x\le y^t$ for real $x,y\ge0$ and $t>0$ (Mathlib, `Real.rpow_inv_le_iff_of_pos`).
- A power series remainder bound for $-\log(1-x)$ on $|x|<1$ (Mathlib, `Real.abs_log_sub_add_sum_range_le`) for the rounded coefficient at $\delta=0.1$.

## Sources

- R. Lande, "Genetics and demography in biological conservation", Science 241 (1988), 1455–1460, <https://doi.org/10.1126/science.3420403>, abstract, for qualitative context only. The exact threshold is derived from the linked Wright-Fisher identity, not attributed to that abstract.
