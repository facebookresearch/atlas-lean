# Perfect security of bivariate BGW verifiable secret sharing

Let $\mathbb F$ be a finite field with distinct nonzero points
$\alpha_1,\ldots,\alpha_n$, and let $0 \le t<n/3$.  A dealer holds a
polynomial $q\in\mathbb F[X]$.  Functionality 5.5 gives party $P_i$ the value
$q(\alpha_i)$ when $\deg q\le t$, and gives every party $\bot$ otherwise.

Protocol 5.6, which uses a random bivariate degree-$t$ polynomial and resolves
inconsistent cross-evaluations by broadcast, perfectly securely realizes this
functionality against every static malicious adversary corrupting at most $t$
parties.

## Depends on

- [Perfect security against static malicious adversaries](../perfect-malicious-security.md)
- [Verifiable secret sharing](../verifiable-secret-sharing.md)

## Proof depends on

- [Bivariate-polynomial tools for BGW verifiable secret sharing](bgw-bivariate-polynomial-tools.md)
- [Linearity, multiplicativity and privacy of Shamir sharing](../secret-sharing-schemes/shamir-sharing-properties.md)

## Sources

- Gilad Asharov and Yehuda Lindell, "A Full Proof of the BGW Protocol for Perfectly Secure Multiparty Computation", *Journal of Cryptology* 30(1):58–151, 2017, §5.4, Functionality 5.5, Protocol 5.6 and Theorem 5.7, pp. 89–97 ([DOI 10.1007/s00145-015-9214-4](https://doi.org/10.1007/s00145-015-9214-4)).
