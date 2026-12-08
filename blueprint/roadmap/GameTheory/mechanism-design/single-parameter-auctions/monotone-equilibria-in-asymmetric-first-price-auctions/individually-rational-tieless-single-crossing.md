# Individually rational tieless single crossing

A [first-price auction](asymmetric-first-price-auctions-with-affiliated-signals.md) satisfies *individually rational tieless single crossing* if, for each bidder $i$, all bids $b_i, b_i' \in B_i$ and all nondecreasing bid functions $b_j$ of the others such that neither $b_i$ nor $b_i'$ ties for the winning bid with positive probability, that is,

$$
\Pr\big(l < \max_{j \ne i} b_j(S_j) \in \{b_i, b_i'\}\big) = 0,
$$

the following holds: if $V_i(b_i', b_{-i} \mid s_i) \ge 0$ and $V_i(b_i', b_{-i} \mid s_i) \ge V_i(b_i, b_{-i} \mid s_i)$, then the second inequality is maintained when $s_i$ rises if $b_i' > b_i$, and when $s_i$ falls if $b_i' < b_i$.

## Depends on

- [Asymmetric first-price auctions with affiliated signals](asymmetric-first-price-auctions-with-affiliated-signals.md)

## Proof depends on

None.

## Sources

- Philip J. Reny and Shmuel Zamir, "On the Existence of Pure Strategy Monotone Equilibria in Asymmetric First-Price Auctions", Econometrica 72(4) (2004), 1105–1125, doi:10.1111/j.1468-0262.2004.00527.x, Section 2, Definition 2.2 (p. 1111).
