# An information structure attaining the minimum winning bids

In a [first-price auction with general information structures](first-price-auctions-with-general-information-structures.md) with a symmetric prior, let the [minimum winning-bid function](the-minimum-winning-bid-function.md) be $\underline\beta$ and $F = Q^{1/N}$ on $[\underline w, \bar w]$. Consider the information structure in which the bidders' signals are independent draws from $F$, correlated with the values so that the highest signal equals $\alpha(v)$ and the bidder with the highest value receives it; for instance, draw $v$ from $\mu$, give a bidder with the highest value, chosen uniformly among ties, the signal $\alpha(v)$, and give each other bidder an independent draw from $F(\cdot)/F(\alpha(v))$. The strategy profile in which every bidder with signal $s$ bids $\underline\beta(s)$ is an efficient equilibrium, the winning bid is $\underline\beta(\alpha(v))$, and the winning-bid distribution is $\underline H$.

## Proof sketch

With $G = F^{N-1}$, $\underline\beta(w)$ is the mean of $x$ under $G$ restricted to $[\underline w, w]$, the symmetric equilibrium bid of the independent private-values model with value distribution $F$. A bidder with signal $s$ who bids $\underline\beta(w)$ for $w < s$ wins only with the highest signal, where his expected value is some $\tilde v(s) \ge s$, so the private-values comparison rules out downward deviations. An upward deviation to $\underline\beta(w)$, $w > s$, also wins when the others' highest signal $x$ lies in $[s, w]$, where the expected value is $x$, so the deviator's surplus is $\tilde v(s)G(s) + \int_s^w x\,G(dx) - \underline\beta(w)G(w)$, which does not depend on $w$.

## Depends on

- [First-price auctions with general information structures](first-price-auctions-with-general-information-structures.md)
- [The minimum winning-bid function](the-minimum-winning-bid-function.md)

## Proof depends on

None.

## Sources

- Dirk Bergemann, Benjamin Brooks and Stephen Morris, "First-Price Auctions with General Information Structures: Implications for Bidding and Revenue", Econometrica 85(1) (2017), 107–143, doi:10.3982/ECTA13958, Section 4.3 and Proposition 2 with its proof (pp. 123–125).
