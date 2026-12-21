# The Nash product has exactly one maximizer above the disagreement point

Let $S \subseteq \mathbb{R}^2$ be a compact convex set, let $d = (d_1, d_2) \in S$, and suppose that some $s \in S$ has $s_1 > d_1$ and $s_2 > d_2$. Let

$$S_d = \{s \in S : s_1 \ge d_1 \text{ and } s_2 \ge d_2\}, \qquad H(s) = (s_1 - d_1)(s_2 - d_2).$$

Then there is exactly one $z \in S_d$ with $H(s) \le H(z)$ for every $s \in S_d$.

## Depends on

- [Compact subset](../../../Topology/compactness/compact-subsets/compact-subset.md)
- [Convex set](../../../Geometry/convex-geometry/convex-set.md)

## Proof depends on

- [The feasible pairs above the disagreement point form a compact set](feasible-pairs-above-disagreement-are-compact.md), for the existence of $z$
- [The Nash product is continuous](continuity-of-the-nash-product.md), for the existence of $z$
- [Extreme value theorem](../../../Topology/compactness/extreme-value-theorem/exists-is-max-on.md), for the existence of $z$
- [The Nash product is strictly quasi-concave where both players gain](strict-quasi-concavity-of-the-nash-product.md), for its uniqueness
- [At a maximizer of the Nash product both players gain strictly](maximizers-of-the-nash-product-improve-on-disagreement.md), for its uniqueness

## Sources

- M. J. Osborne and A. Rubinstein, *Bargaining and Markets*, Academic Press, San Diego, 1990, ISBN 0-12-528632-5: Definition 2.1, §2.1, p. 10 (the hypotheses on $S$ and $d$), and the formula (2.1) for $f^N$ in Theorem 2.2 with part (a) of the proof of that theorem, §2.3, p. 13 (a maximizer exists since $S_d$ is compact and $H$ is continuous; it is unique since $H$ is strictly quasi-concave on the pairs of $S$ above $d$ in both coordinates, such a pair exists, and $S$ is convex). Read in the authors' reprint of 23 February 2005, which corrects the errors the authors list and keeps the book's page numbers, in the Internet Archive capture of 2 May 2005: <https://web.archive.org/web/20050502080212/http://www.economics.utoronto.ca/osborne/bm/bargmkt.pdf> (PDF pages 22 and 25).
- J. F. Nash, Jr., "The Bargaining Problem", *Econometrica* 18(2), 1950, pp. 155–162, <https://doi.org/10.2307/1907266>, read in JSTOR's scan of the published pages: pp. 157–159, where the disagreement point is the origin.
