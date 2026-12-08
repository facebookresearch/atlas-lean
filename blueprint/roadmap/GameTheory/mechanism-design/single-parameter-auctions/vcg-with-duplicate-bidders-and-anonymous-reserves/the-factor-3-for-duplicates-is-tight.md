# The factor 3 for duplicates is tight

The [bound for duplicates under monotone hazard rates](vcg-with-duplicates-3-approximates-the-optimal-revenue-under-monotone-hazard-rates.md) cannot be improved, even for identically distributed bidders: for every $\varepsilon > 0$ there are a downward-closed environment, a monotone-hazard-rate distribution with bounded support, and a truthful, individually rational mechanism $M$ in the original environment such that, with i.i.d. valuations, VCG with duplicates earns at most $(\tfrac13 + \varepsilon)\,\mathbb{E}[M(v)]$.

## Depends on

- [VCG with duplicates 3-approximates the optimal revenue under monotone hazard rates](vcg-with-duplicates-3-approximates-the-optimal-revenue-under-monotone-hazard-rates.md)
- [Duplicated environments and VCG with duplicates](duplicated-environments-and-vcg-with-duplicates.md)

## Proof depends on

None.

## Expansion

The source's sketch: $n$ small bidders with exponential values of rate $1$ and a big bidder with value $(\tfrac32 - \varepsilon)n$, feasible sets as in the tightness example for monopoly reserves. A pair of small bidders has expected maximum $\tfrac32$ and minimum $\tfrac12$, so VCG with duplicates serves small bidders and earns about $n/2$. A good expansion proves the concentration bounds and makes the example i.i.d. by truncation and groups, as in that example.

## Sources

- Jason D. Hartline and Tim Roughgarden, "Simple versus Optimal Mechanisms", Proceedings of the 10th ACM Conference on Electronic Commerce (EC 2009), 225–234, doi:10.1145/1566374.1566407 (conference version, course-hosted copy: https://courses.cs.duke.edu/compsci590.2/spring17/Hartline.Roughgarden-2009.pdf), Section 4.1, Example 4.3.
