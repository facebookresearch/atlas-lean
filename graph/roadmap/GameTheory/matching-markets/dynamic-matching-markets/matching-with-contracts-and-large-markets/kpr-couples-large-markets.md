# Matching with couples in large markets

In large random markets where the number of couples grows more slowly than the market, a stable matching exists with probability tending to one and truthful reporting is an approximate equilibrium.

**Setting.** A sequence of random markets indexed by the number $n$ of hospitals, with at most a constant multiple of $n$ single doctors and $c_n$ couples. Hospitals have bounded capacities and responsive preferences; doctors' and couples' preference lists have bounded length and are drawn independently from distributions whose popularity weights are bounded, as specified in the source.

**Theorem (Kojima, Pathak and Roth 2013, Theorem 1).** Suppose the market sequence is regular as in Definition 1: for constants $a<1/2$, $r\ge1$ and $0<\gamma<(1-2a)/r$, the number of singles is $O(n)$, $c_n=O(n^a)$, each list has length at most $\gamma\log n$, and the ratio of any two hospital sampling probabilities for each doctor is at most $r$, in the source's random market model. Then the probability that a stable matching exists tends to one as $n\to\infty$.

## Expansion

- Run deferred acceptance for singles, then insert couples one at a time, tracking rejection chains.
- Show that with high probability each rejection chain ends at a hospital with a vacancy before displacing a couple, since vacancies are plentiful in large markets.
- Bound the probability of a failure by the expected number of chain collisions, which vanishes when couples are sublinear.
- Derive approximate incentive compatibility from the vanishing probability that any report changes the outcome.

## Depends on

None.

## Proof depends on

None.

## Sources

- [Kojima, Pathak and Roth, Matching with Couples: Stability and Incentives in Large Markets, The Quarterly Journal of Economics 128 (2013), 1585-1632](https://doi.org/10.1093/qje/qjt019)
