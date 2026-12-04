# Pairwise second-price bids order marginal values

In the setting of [multi-unit auctions with interdependent values](multi-unit-auctions-with-interdependent-downward-sloping-values.md) under A.1–A.3, define for $i \ne j$, units $k, l$ and signals $s$, writing $(\sigma, s_{-j})$ for $s$ with $\sigma$ in bidder $j$'s place,

$$
\hat b_{ik}^{jl}(s_{-j}) = \begin{cases} \inf \{ v_{ik}(\sigma, s_{-j}) : v_{ik}(\sigma, s_{-j}) < v_{jl}(\sigma, s_{-j}) \} & \text{if } v_{ik}(s_i, s_{-j}) < v_{jl}(s_i, s_{-j}), \\ \sup \{ v_{ik}(\sigma, s_{-j}) : v_{ik}(\sigma, s_{-j}) > v_{jl}(\sigma, s_{-j}) \} & \text{if } v_{ik}(s_i, s_{-j}) > v_{jl}(s_i, s_{-j}), \\ v_{ik}(s_i, s_{-j}) & \text{if they are equal.} \end{cases}
$$

Then $\hat b_{ik}^{jl}(s_{-j}) \ge \hat b_{jl}^{ik}(s_{-i})$ implies

$$
\hat b_{ik}^{jl}(s_{-j}) \ge v_{ik}(s) \ge v_{jl}(s) \ge \hat b_{jl}^{ik}(s_{-i}).
$$

## Depends on

- [Multi-unit auctions with interdependent downward-sloping values](multi-unit-auctions-with-interdependent-downward-sloping-values.md)

## Proof depends on

None.

## Sources

- Motty Perry and Philip J. Reny, "An Efficient Auction", Econometrica 70(3) (2002), 1199–1212, doi:10.1111/1468-0262.00322, Section 4, equation (4.2), and the Appendix, Lemma and its proof (pp. 1206, 1209–1210).
