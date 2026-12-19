# Bivariate-polynomial tools for BGW verifiable secret sharing

The security proof for bivariate BGW verifiable secret sharing uses the
interpolation, consistency and secrecy properties of degree-$t$ bivariate
polynomials evaluated at the parties' public points.

## Expansion

Split this node into the three results used by the VSS proof:

1. Given $t+1$ distinct field elements and arbitrary degree-$t$ univariate
   polynomials at those elements, there is a unique degree-$t$ bivariate
   polynomial having them as slices (Claim 5.2).
2. Pairwise-consistent horizontal and vertical slices held by at least $t+1$
   parties come from a unique degree-$t$ bivariate polynomial (Claim 5.3).
3. The views of at most $t$ parties have identical distributions for any two
   degree-$t$ dealer polynomials agreeing at those parties' points (Claim 5.4).

## Depends on

- [Linearity, multiplicativity and privacy of Shamir sharing](../secret-sharing-schemes/shamir-sharing-properties.md)

## Sources

- Gilad Asharov and Yehuda Lindell, "A Full Proof of the BGW Protocol for Perfectly Secure Multiparty Computation", *Journal of Cryptology* 30(1):58–151, 2017, §5.3, Claims 5.2–5.4, pp. 87–89 ([DOI 10.1007/s00145-015-9214-4](https://doi.org/10.1007/s00145-015-9214-4)).
