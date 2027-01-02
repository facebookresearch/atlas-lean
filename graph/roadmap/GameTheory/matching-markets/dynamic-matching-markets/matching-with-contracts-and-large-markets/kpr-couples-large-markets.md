# Matching with couples in large markets

In regular large random markets with $n$ hospitals, preference lists of length at most a small multiple of $\log n$ and $O(n^a)$ couples for some $a<1/2$, a stable matching exists with probability tending to one; if the lists and the utilities are bounded, truthful reporting is also an approximate equilibrium.

**Setting.** A sequence of random markets indexed by the number $n$ of hospitals, with at most a constant multiple of $n$ single doctors and $c_n$ couples. Hospitals have bounded capacities and responsive preferences; doctors' and couples' preference lists have bounded length and are drawn independently from distributions whose popularity weights are bounded, as specified in the source.

**Theorem (Kojima, Pathak and Roth 2013, Theorem 1).** Suppose the market sequence is regular as in Definition 1: for constants $a<1/2$, $r\ge1$ and $0<\gamma<(1-2a)/r$, the number of singles is $O(n)$, $c_n=O(n^a)$, each list has length at most $\gamma\log n$, and the ratio of any two hospital sampling probabilities for each doctor is at most $r$, in the source's random market model. Then the probability that a stable matching exists tends to one as $n\to\infty$.

**Theorem (Kojima, Pathak and Roth 2013, incentives).** Suppose in addition that the length of the lists has a fixed bound and that the utilities, with $0$ for being unmatched, are bounded over the whole sequence. Let hospitals, single doctors and couples report preferences to the mechanism of the source, which runs doctor-proposing deferred acceptance for the singles and then lets the couples apply one after another. Then for every $\varepsilon>0$ truthful reporting is an $\varepsilon$-Bayes–Nash equilibrium for all large $n$.

## Expansion

- Run deferred acceptance for singles, then insert couples one at a time, tracking rejection chains.
- Show that with high probability each rejection chain ends, at a hospital with a vacancy or because a rejected doctor has exhausted the list, before displacing a couple, since vacancies are plentiful in large markets.
- Bound the probability of a failure by the expected number of chain collisions, which vanishes under the stated bounds on couples and list lengths. A sublinear number of couples is not enough for this step: an estimate of order $c_n^2/n$ does not vanish for $c_n=n^{3/4}$.
- Approximate incentive compatibility needs a bound on the probability that a misreport is profitable; a report can change the outcome with high probability without being profitable. For a single doctor deferred acceptance is strategy-proof, and with high probability the applications of the couples do not reach her position. A hospital gains only if the doctors it turns away start a chain of rejections that leads back to it, and with many vacancies this is unlikely. Since utilities are bounded, the expected gain is small.

## Depends on

None.

## Proof depends on

None.

## Sources

- [Kojima, Pathak and Roth, Matching with Couples: Stability and Incentives in Large Markets, The Quarterly Journal of Economics 128 (2013), 1585-1632](https://doi.org/10.1093/qje/qjt019)
- [The authors' manuscript](https://dash.harvard.edu/server/api/core/bitstreams/7312037d-fc4a-6bd4-e053-0100007fdf3b/content), Section 6, Definition 2 and Theorem 2: incentives
