# Perfect security of BGW shared multiplication

Suppose the honest parties hold evaluations of two degree-$t$ polynomials
$f_a,f_b$.  The malicious multiplication functionality lets the adversary
choose the output evaluations at the corrupted parties' points, then chooses a
random degree-$t$ polynomial $f_{ab}$ satisfying those constraints and
$f_{ab}(0)=f_a(0)f_b(0)$, and gives every honest party its evaluation of
$f_{ab}$.

For $t<n/3$, Protocol 6.17 perfectly securely realizes this functionality
against static malicious adversaries in the hybrid model for verifiably sharing
shares and verified product sharing.

## Depends on

- [Perfect security against static malicious adversaries](../perfect-malicious-security.md)
- [Perfect security of verifiably sharing shares](bgw-subshare-vss-security.md)
- [Perfect security of BGW verified product sharing](bgw-verified-product-sharing-security.md)
- [BGW degree reduction and gate privacy](bgw-degree-reduction.md)

## Sources

- Gilad Asharov and Yehuda Lindell, "A Full Proof of the BGW Protocol for Perfectly Secure Multiparty Computation", *Journal of Cryptology* 30(1):58–151, 2017, §6.7, Functionality 6.16, Protocol 6.17 and Theorem 6.18, pp. 133–140 ([DOI 10.1007/s00145-015-9214-4](https://doi.org/10.1007/s00145-015-9214-4)).
