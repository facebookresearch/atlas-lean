# Uniform-price auctions are generically inefficient

In [the flat-demands model](uniform-price-and-pay-as-bid-auctions-with-flat-demands.md) with the generalized winner's curse, the uniform-price auction has an ex post efficient equilibrium if and only if all capacities are equal, $\lambda_i = \lambda$, $1/\lambda$ is an integer, and $w_i^+(x, x) = w_j^+(x, x)$ for all bidders $i, j$ and types $x$.

## Proof sketch

By [the flat-bids lemma](efficient-equilibria-require-symmetric-flat-bids.md), an efficient equilibrium needs flat bids at $w_i^+(s_i, s_i)$; bids for small quantities are never pivotal and, under the generalized winner's curse, equal $w_i^q(s_i, s_i)$. Unless capacities are equal with $1/\lambda$ an integer, the bidder with the largest capacity can be pivotal for large quantities, where shading its bid slightly below $w_i^+$ is strictly profitable: demand reduction breaks flatness and hence efficiency.

## Depends on

- [Uniform-price and pay-as-bid auctions with flat demands](uniform-price-and-pay-as-bid-auctions-with-flat-demands.md)

## Proof depends on

- [Efficient equilibria require symmetric flat bids](efficient-equilibria-require-symmetric-flat-bids.md)

## Sources

- Lawrence M. Ausubel, Peter Cramton, Marek Pycia, Marzena Rostek and Marek Weretka, "Demand Reduction and Inefficiency in Multi-Unit Auctions", Review of Economic Studies 81(4) (2014), 1366–1400, doi:10.1093/restud/rdu023, Section 4.2.1, Theorem 1, and Appendix A, Lemma 2 (pp. 1380–1381, 1394–1396).
