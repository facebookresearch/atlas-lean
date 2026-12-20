# A signed product expectation equals a pairing of crossed coordinate derivatives

On the uniform bit cube let $f$ be unchanged by flipping $i$, and let $g$ be unchanged by
flipping a different position $j$. Write $D_k u$ for half the value with bit $k$ set to true
minus half the value with that bit set to false. Then weighting $fg$ by the two bit signs
has the same expectation as multiplying $D_j f$ by $D_i g$. Both scores may be real-valued.

## Sources

- R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1), May 2021 arXiv edition, Exercise 2.19, p. 62, which asks for an identity between a signed product and a product of crossed derivatives for two tests ignoring different bits. The finite flip-averaging proof is given here.
