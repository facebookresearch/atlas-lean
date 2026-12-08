# The minimum winning-bid function

In a [first-price auction with general information structures](first-price-auctions-with-general-information-structures.md), let $\alpha(v)$ be the average of the $N - 1$ lowest values in the profile $v$,

$$
\alpha(v) = \frac{1}{N - 1}\Big(\sum_{i=1}^N v_i - \max_i v_i\Big),
$$

let $Q(w) = \mu(\{v : \alpha(v) \le w\})$ be its distribution function, continuous by assumption, and let $\underline w$ and $\bar w$ be the minimum and maximum of its support. The *minimum winning-bid function* is $\underline\beta(\underline w) = \underline w$ and, for $w > \underline w$,

$$
\underline\beta(w) = \frac{1}{Q^{(N-1)/N}(w)} \int_{\underline w}^{w} x\,\frac{N - 1}{N}\,\frac{Q(dx)}{Q^{1/N}(x)},
$$

the minimum winning-bid distribution is $\underline H(b) = Q(\underline\beta^{-1}(b))$ with $\underline\beta^{-1}(b) = \sup\{w : \underline\beta(w) \le b\}$ (and $\underline H(b) = 0$ when no such $w$ exists), the *minimum revenue* is $\underline R = \int_{\underline w}^{\bar w} \underline\beta(x)\,Q(dx)$, and the *maximum bidder surplus* is $\bar U = T - \underline R$.

## Depends on

- [First-price auctions with general information structures](first-price-auctions-with-general-information-structures.md)

## Proof depends on

None.

## Sources

- Dirk Bergemann, Benjamin Brooks and Stephen Morris, "First-Price Auctions with General Information Structures: Implications for Bidding and Revenue", Econometrica 85(1) (2017), 107–143, doi:10.3982/ECTA13958, Section 4.1, equations (5)–(7) and the definitions of minimum revenue and maximum bidder surplus (pp. 116–118).
