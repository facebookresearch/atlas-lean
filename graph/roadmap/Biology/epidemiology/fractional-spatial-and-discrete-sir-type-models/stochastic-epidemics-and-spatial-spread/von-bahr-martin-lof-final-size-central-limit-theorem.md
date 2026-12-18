# von Bahr–Martin-Löf threshold limit theorem for the final size

For the general stochastic SIR epidemic with $R_0>1$, conditionally on a major outbreak the final size in a population of size $N$ is asymptotically normal around $N\tau$ with an explicit variance, while conditionally on a minor outbreak it converges to the total progeny of a mixed-Poisson branching process.

Let a closed population of size $N$ start with one infective, each infective having an i.i.d. infectious period with mean $\iota>0$ and coefficient of variation $c_v\ge 0$, and contacting each other individual at rate $\beta/N$, so $R_0=\beta\iota>1$. Let $\tau\in(0,1)$ solve $1-\tau=e^{-R_0\tau}$ and $Z_N$ be the final number infected.

**Theorem (von Bahr and Martin-Löf, 1980).** Under the hypotheses above, with the major-outbreak event $\{Z_N>\log N\}$, whose probability tends to $1-q$ where $q<1$ is the extinction probability of the branching process with mixed Poisson offspring of mean $\beta T$, $T$ the infectious period, conditionally on $\{Z_N>\log N\}$

$$
\sqrt{N}\Bigl(\frac{Z_N}{N}-\tau\Bigr)\xrightarrow{\ d\ }\mathcal{N}\!\left(0,\ \frac{\tau(1-\tau)\bigl(1+c_v^2R_0^2(1-\tau)\bigr)}{\bigl(1-R_0(1-\tau)\bigr)^2}\right),
$$

and conditionally on $\{Z_N\le\log N\}$, $Z_N$ converges in distribution to the total progeny of that branching process conditioned on extinction; the variance combines the binomial variability of escape and the variability of the infectious periods, and its denominator $1-R_0(1-\tau)$ is positive.

## Depends on

None.

## Proof depends on

- [R₀ > 1, few immune, θ > 0: a δ₀ > 0 has P(F < δ₀N) ≤ q + θ eventually as N → ∞](../../stochastic-epidemic-models/final-size-of-a-stochastic-epidemic-in-a-large-p/exists-eventually-measure-real-final-siz.md)
- [Lindeberg–Feller central limit theorem](../../../../Probability/central-limit-theorems/lindeberg-feller-central-limit-theorem/lindeberg-feller-clt-triangular.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Random-graph (Reed-Frost type) representation of the final outcome.
2. Embedding of the final size as the first passage of a random walk and its functional central limit theorem.
3. Delta method at the crossing point and the explicit asymptotic variance.

## Sources

- [B. von Bahr and A. Martin-Löf, *Threshold limit theorems for some epidemic processes*, Advances in Applied Probability 12 (1980), 319-349](https://doi.org/10.2307/1426600)
