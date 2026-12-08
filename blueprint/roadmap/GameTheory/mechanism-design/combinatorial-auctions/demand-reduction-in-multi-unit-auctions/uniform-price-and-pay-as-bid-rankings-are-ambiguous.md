# Uniform-price and pay-as-bid rankings are ambiguous

In [the flat-demands model](uniform-price-and-pay-as-bid-auctions-with-flat-demands.md) the efficiency and revenue rankings of the uniform-price and pay-as-bid auctions are ambiguous. In symmetric environments with equal capacities and monotone marginal revenue ($MR_i(v_i) = v_i - (1 - F_i(v_i))/f_i(v_i)$ nondecreasing in $v_i$), the pay-as-bid auction dominates in both revenue and efficiency, strictly when $1/\lambda$ is not an integer; with capacities $\lambda_i = 1$ (outside the model's range $\lambda_i < 1$, as in the source) and independent values drawn from truncations $F_i(v) = (F(v) - F(\underline v_i))/(1 - F(\underline v_i))$ of one distribution $F$ with monotone marginal revenue, the uniform-price auction dominates in both, strictly if some $F_i \ne F_j$.

## Proof sketch

With symmetric bidders the pay-as-bid auction is efficient by [the pay-as-bid result](pay-as-bid-efficiency-requires-symmetric-bidders.md) while [the uniform-price auction is not](uniform-price-auctions-are-generically-inefficient.md), and revenue follows the allocation through the monotone marginal revenue. With unit capacities the uniform-price auction becomes a second-price auction, which is efficient, while asymmetric truncations make every first-price (pay-as-bid) equilibrium inefficient.

## Depends on

- [Uniform-price and pay-as-bid auctions with flat demands](uniform-price-and-pay-as-bid-auctions-with-flat-demands.md)

## Proof depends on

- [Uniform-price auctions are generically inefficient](uniform-price-auctions-are-generically-inefficient.md)
- [Efficient uniform-price equilibria in symmetric and private-value models](efficient-uniform-price-equilibria-in-symmetric-and-private-value-models.md)
- [Pay-as-bid efficiency requires symmetric bidders](pay-as-bid-efficiency-requires-symmetric-bidders.md)

## Sources

- Lawrence M. Ausubel, Peter Cramton, Marek Pycia, Marzena Rostek and Marek Weretka, "Demand Reduction and Inefficiency in Multi-Unit Auctions", Review of Economic Studies 81(4) (2014), 1366–1400, doi:10.1093/restud/rdu023, Section 4.3, Propositions 4–5 and Theorem 2 (pp. 1383–1384).
