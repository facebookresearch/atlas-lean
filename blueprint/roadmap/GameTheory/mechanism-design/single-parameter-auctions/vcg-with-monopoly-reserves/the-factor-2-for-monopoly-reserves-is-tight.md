# The factor 2 for monopoly reserves is tight

The [bound for monopoly reserves](vcg-with-monopoly-reserves-2-approximates-the-optimal-revenue-under-monotone-hazard-rates.md) cannot be improved, even for identically distributed bidders: for every $\varepsilon > 0$ there are a downward-closed environment, a monotone-hazard-rate distribution $F$ with bounded support, and a truthful, individually rational mechanism $M$ such that, with valuations i.i.d. from $F$, $\mathbb{E}[\mathrm{VCG}_r(v)]$ $\le (\tfrac12 + \varepsilon)\,\mathbb{E}[M(v)]$, where every reserve $r_i$ is the monopoly price of $F$.

## Depends on

- [VCG with monopoly reserves 2-approximates the optimal revenue under monotone hazard rates](vcg-with-monopoly-reserves-2-approximates-the-optimal-revenue-under-monotone-hazard-rates.md)
- [Single-parameter environments and VCG with reserves](single-parameter-environments-and-vcg-with-reserves.md)

## Proof depends on

None.

## Expansion

The source sketches two steps. First, a non-identical example: $n$ small bidders with exponential values of rate $1$ and a big bidder with value $(2 - \varepsilon)n/e$, feasible sets those not containing the big bidder together with a small one; serving the big bidder earns $(2 - \varepsilon)n/e$, while $\mathrm{VCG}_r$ serves the about $n/e$ small bidders above their reserve $1$ and earns about $n/e$. Second, truncate the exponential at a large $H$ and simulate the big bidder by about $(2 - \varepsilon)n/(eH)$ groups of small bidders, each running a single-item auction whose two highest values are close to $H$. A good expansion fixes $H$, the group sizes and the deterministic big value's replacement, and proves the concentration bounds with explicit error terms.

## Sources

- Jason D. Hartline and Tim Roughgarden, "Simple versus Optimal Mechanisms", Proceedings of the 10th ACM Conference on Electronic Commerce (EC 2009), 225–234, doi:10.1145/1566374.1566407 (conference version, course-hosted copy: https://courses.cs.duke.edu/compsci590.2/spring17/Hartline.Roughgarden-2009.pdf), Section 3.1, Example 3.3.
