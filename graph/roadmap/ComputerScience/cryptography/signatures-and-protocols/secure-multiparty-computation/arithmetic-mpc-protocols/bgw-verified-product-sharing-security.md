# Perfect security of BGW verified product sharing

Let $\mathbb F$ be a finite field with distinct nonzero points
$\alpha_1,\ldots,\alpha_n$, and let $0\le t<n/3$.  A dealer holds two
degree-$t$ polynomials $A,B$, while party $P_i$ holds their evaluations
$A(\alpha_i),B(\alpha_i)$.  If the dealer is honest, Functionality 6.13 chooses
a uniformly random degree-$t$ polynomial $C$ with
$C(0)=A(0)B(0)$, gives $C$ to the dealer and gives each party $C(\alpha_i)$.
If the dealer is corrupt, the ideal adversary learns $A,B$ and chooses $C$; the
functionality replaces $C$ by the constant polynomial $A(0)B(0)$ whenever
$\deg C>t$ or $C(0)\ne A(0)B(0)$.

Protocol 6.14 perfectly securely realizes this functionality against static
malicious adversaries in the hybrid model for bivariate verifiable secret
sharing and secure shared-polynomial evaluation.

## Depends on

- [Perfect security against static malicious adversaries](../perfect-malicious-security.md)
- [Perfect security of bivariate BGW verifiable secret sharing](bgw-bivariate-vss-security.md)
- [Perfectly secure evaluation of a shared polynomial](bgw-shared-polynomial-evaluation-security.md)

## Proof depends on

- [BGW degree reduction and gate privacy](bgw-degree-reduction.md)
- [Robust Shamir reconstruction against malicious parties via Reed–Solomon decoding](bgw-malicious-reed-solomon-reconstruction.md)

## Sources

- Gilad Asharov and Yehuda Lindell, "A Full Proof of the BGW Protocol for Perfectly Secure Multiparty Computation", *Journal of Cryptology* 30(1):58–151, 2017, §6.6, Functionality 6.13, Protocol 6.14 and Theorem 6.15, pp. 122–133 ([DOI 10.1007/s00145-015-9214-4](https://doi.org/10.1007/s00145-015-9214-4)).
