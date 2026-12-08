# Standard auctions are strategically equivalent on the maximum signal model

Let a mechanism be [standard](revenue-guarantees-and-standard-auctions.md) and let $\beta$ be a symmetric, strictly monotone pure-strategy equilibrium of it in the independent private-values model $\mathcal S^{\mathrm{IPV}}$. Then $\beta$ is also an equilibrium of the mechanism in the maximum signal model $\mathcal S^*$.

## Proof sketch

Against $\beta$, bidding $\beta(s'_i)$ wins exactly when $s'_i$ exceeds the others' highest signal, and by revenue equivalence in the private-values model the interim payment equals that of the first-price auction's monotone equilibrium up to a constant. So a deviation from $\beta(s_i)$ to $\beta(s'_i)$ in $\mathcal S^*$ is profitable exactly when the corresponding deviation is profitable in the first-price auction's monotone equilibrium on $\mathcal S^*$, which it is not; there a downward deviation wins only with the highest signal, where the expected value exceeds the signal and surplus is single-peaked in the bid, and an upward deviation's surplus does not depend on the bid. Messages outside the range of $\beta$ give an allocation already given by an equilibrium bid at no lower transfer.

## Depends on

- [Revenue guarantees and standard auctions](revenue-guarantees-and-standard-auctions.md)

## Proof depends on

None.

## Sources

- Dirk Bergemann, Benjamin Brooks and Stephen Morris, "Revenue Guarantee Equivalence", American Economic Review 109(5) (2019), 1911–1929, doi:10.1257/aer.20180773, Section III.B, Proposition 2 and its proof (pp. 1922–1923).
