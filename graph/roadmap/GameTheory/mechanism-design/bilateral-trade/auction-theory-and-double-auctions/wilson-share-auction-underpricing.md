# Wilson share auctions

In a uniform-price share auction with a common value, bidders can sustain Nash equilibria in demand schedules at any price strictly below the value, so the share auction can sell the good far below the price competitive bidding for the whole unit would yield.

**Setting.** Consider the [uniform-price share auction](uniform-price-share-auction.md) with $n\geq2$ risk-neutral bidders, strategies given by demand schedules as defined there, and a commonly known value $v>0$ of the whole unit. (Wilson allows an uncertain common value; with risk-neutral bidders sharing the expectation $v$ and no private information, this is the same game.)

**Theorem (Wilson 1979).** For every $p^*\in[0,v)$, the symmetric profile

$$ x_i(p)=\min\Big\{1,\;\frac1n\Big(\frac{v-p}{v-p^*}\Big)^{1/(n-1)}\Big\}\ \text{for }0\leq p\leq v,\qquad x_i(p)=0\ \text{for }p>v, $$

is a Nash equilibrium with clearing price $p^*$, in which each bidder receives the share $1/n$ and earns $(v-p^*)/n$.

**Remarks.**

- For $n=2$ the schedules are linear in the uncapped range, and $p^*=v/2$ gives an equilibrium at half the value.
- The construction works because each bidder faces a residual supply curve that the others' schedules make steep, so lowering the price costs her too much quantity.

## Depends on

- [Share auction (uniform price)](uniform-price-share-auction.md)

## Proof depends on

- [Share auction (uniform price)](uniform-price-share-auction.md)

## Sources

- R. Wilson, Auctions of Shares, Quarterly Journal of Economics 93(4) (1979) 675-689: [doi:10.2307/1884475](https://doi.org/10.2307/1884475).
