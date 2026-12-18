# Sudbury's law of large numbers for the Maki–Thompson rumour

In the Maki–Thompson rumour process, where a spreader tells a randomly chosen person and stops on contacting someone who already knows, the proportion of the population that never hears the rumour converges in probability to $\theta\approx 0.203$.

Let a population of size $n$ start with one spreader and $n-1$ ignorants. At each step a uniformly chosen spreader contacts a uniformly chosen other individual; an ignorant contacted becomes a spreader, and if the contacted individual is a spreader or stifler the initiating spreader becomes a stifler. The process stops when no spreaders remain, with $X_n$ ignorants left.

**Theorem (Sudbury, 1985).** Under the hypotheses above, $X_n/n\to\theta$ in probability as $n\to\infty$, where $\theta$ is the root in $(0,1)$ of

$$
\theta=e^{-2(1-\theta)} .
$$

The proof embeds the jump chain in a time-changed process and controls it by martingale arguments, giving the same limit as the Daley–Kendall model.

## Depends on

None.

## Proof depends on

- [Optional stopping for submartingales at a bounded stopping time](../../../../Probability/martingales/optional-stopping-theorem/bounded-optional-stopping.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Maki-Thompson jump chain and its random time change.
2. Martingale for the ignorant count and concentration estimates.
3. Identification of the limiting ignorant fraction.

## Sources

- [A. Sudbury, *The proportion of the population never hearing a rumour*, Journal of Applied Probability 22 (1985), 443-446](https://doi.org/10.2307/3213787)
