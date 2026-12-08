# Two bidders where VCG with duplicates earns three quarters

In a single-item setting, let bidder $1$ have value $1$ and bidder $2$ a value with distribution $F_2(z) = 1 - 1/(z + 1)$ on $[0, \infty)$, which is regular with virtual valuation $\varphi_2 \equiv -1$. The Vickrey auction with duplicates earns expected revenue $\tfrac32$, while for every $H > 0$ the truthful mechanism that offers bidder $2$ the price $H$ and otherwise sells to bidder $1$ at price $1$ earns $2H/(H + 1)$. So the [factor for duplicates in matroids](vcg-with-duplicates-2-approximates-the-optimal-revenue-in-matroid-environments.md) is at least $4/3$, even for one item.

## Proof sketch

$(1 - F_2)/f_2 = z + 1$, so $\varphi_2(z) = -1$. In the duplicated setting the bids are $1, 1, v_2, v_{2'}$ and the Vickrey revenue is the second-highest bid, $\max\{1, \min\{v_2, v_{2'}\}\}$; since $\Pr[\min\{v_2, v_{2'}\} > z] = (z + 1)^{-2}$, its expectation is $1 + \int_1^\infty (z + 1)^{-2}\,dz = \tfrac32$. The posted-price mechanism earns $H/(H + 1) + 1 \cdot H/(H + 1)$.

## Depends on

- [VCG with duplicates 2-approximates the optimal revenue in matroid environments](vcg-with-duplicates-2-approximates-the-optimal-revenue-in-matroid-environments.md)
- [Single-parameter environments and VCG with reserves](../vcg-with-monopoly-reserves/single-parameter-environments-and-vcg-with-reserves.md)
- [Duplicated environments and VCG with duplicates](duplicated-environments-and-vcg-with-duplicates.md)

## Proof depends on

None.

## Sources

- Jason D. Hartline and Tim Roughgarden, "Simple versus Optimal Mechanisms", Proceedings of the 10th ACM Conference on Electronic Commerce (EC 2009), 225–234, doi:10.1145/1566374.1566407 (conference version, course-hosted copy: https://courses.cs.duke.edu/compsci590.2/spring17/Hartline.Roughgarden-2009.pdf), Section 4.2, Example 4.6.
