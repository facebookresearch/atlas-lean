# Monopoly reserves have no constant guarantee for regular distributions

The monotone hazard rate cannot be weakened to regularity in the [bound for monopoly reserves](vcg-with-monopoly-reserves-2-approximates-the-optimal-revenue-under-monotone-hazard-rates.md): for every $C > 0$ there are a downward-closed environment, a regular distribution $F$ with a density continuous and positive on a bounded interval, and a truthful, individually rational mechanism $M$ such that, with valuations i.i.d. from $F$, $\mathbb{E}[M(v)] \ge C\,\mathbb{E}[\mathrm{VCG}_r(v)]$, where every reserve $r_i$ is the monopoly price of $F$.

## Depends on

- [VCG with monopoly reserves 2-approximates the optimal revenue under monotone hazard rates](vcg-with-monopoly-reserves-2-approximates-the-optimal-revenue-under-monotone-hazard-rates.md)
- [Single-parameter environments and VCG with reserves](single-parameter-environments-and-vcg-with-reserves.md)

## Proof depends on

None.

## Expansion

The source's sketch takes $n$ small bidders with values from the equal-revenue distribution on $[1, H]$ (monopoly price $1$) and a big bidder with a deterministic value; for large $n$, $\mathrm{VCG}_r$ serves all small bidders and earns about $n$, while the small bidders' total value concentrates near $n \ln H$. A good expansion takes the big bidder's value of order $n \ln H$, comparable to the small bidders' total value, perturbs the distribution to a regular density with a unique monopoly price, replaces the big bidder by groups of i.i.d. bidders as in the tightness example for MHR distributions, and proves the concentration bounds.

## Sources

- Jason D. Hartline and Tim Roughgarden, "Simple versus Optimal Mechanisms", Proceedings of the 10th ACM Conference on Electronic Commerce (EC 2009), 225–234, doi:10.1145/1566374.1566407 (conference version, course-hosted copy: https://courses.cs.duke.edu/compsci590.2/spring17/Hartline.Roughgarden-2009.pdf), Section 3.1, Example 3.4.
