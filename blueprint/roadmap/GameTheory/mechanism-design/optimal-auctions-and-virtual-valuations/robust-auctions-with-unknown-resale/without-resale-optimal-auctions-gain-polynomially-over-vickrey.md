# Without resale optimal auctions gain polynomially over Vickrey

Let $F$ and $\hat F$ be regular distributions on $[0,1]$ with twice-differentiable densities $f, \hat f$ such that $f(1), \hat f(1) > 0$ and $f'(1)/f(1) < \hat f'(1)/\hat f(1)$. There is a constant $c' > 0$ such that, for every even $n$, with $n/2$ bidders drawn from $F$ and $n/2$ from $\hat F$, independently, and no resale, the expected revenue of Myerson's optimal auction exceeds that of the Vickrey auction by at least $c'/n^3$. With the [exponential bound under worst-case resale](reserve-prices-gain-exponentially-little-under-worst-case-resale.md), uncertainty about resale matters more for auction design than optimizing reserve prices.

## Depends on

- [Virtual valuation](../virtual-value.md)

## Proof depends on

None.

## Expansion

The source proves it in its Online Appendix. A good expansion locates where the two virtual valuations differ near the top of the support, using $f'(1)/f(1) < \hat f'(1)/\hat f(1)$, and bounds from below the probability, of order $n^{-2}$ or more, that the two highest values come from different distributions and are close enough that Myerson's auction allocates differently from Vickrey's, with a revenue gain of order at least $n^{-1}$ on that event.

## Sources

- Gabriel Carroll and Ilya Segal, "Robustly Optimal Auctions with Unknown Resale Opportunities", Review of Economic Studies 86(4) (2019), 1527–1555, doi:10.1093/restud/rdy041 (advance article 2018), Section 5.2, Proposition 3(b) (p. 19).
