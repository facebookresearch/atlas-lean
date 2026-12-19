# Perfect security of corruption-aware matrix multiplication

Fix a public matrix $A \in \mathbb F^{n\times m}$.  Each party $P_i$ supplies
a degree-$t$ polynomial $g_i$.  Functionality 6.4 first receives the honest
parties' polynomials and sends their evaluations at every corrupted party's
point to the ideal adversary.  Only then does the adversary supply the corrupted
parties' polynomials; a missing or over-degree polynomial is replaced by zero.
The functionality forms $Y=(g_1,\ldots,g_n)A$, gives every honest party $Y(0)$
and its shares of all input polynomials, and gives the ideal adversary $Y$
together with the corrupted parties' outputs.

For $t<n/3$, Protocol 6.5 perfectly securely realizes this functionality
against static malicious adversaries in the verifiable-secret-sharing hybrid
model.

## Depends on

- [Perfect security against static malicious adversaries](../perfect-malicious-security.md)
- [Perfect security of bivariate BGW verifiable secret sharing](bgw-bivariate-vss-security.md)
- [Robust Shamir reconstruction against malicious parties via Reed–Solomon decoding](bgw-malicious-reed-solomon-reconstruction.md)

## Sources

- Gilad Asharov and Yehuda Lindell, "A Full Proof of the BGW Protocol for Perfectly Secure Multiparty Computation", *Journal of Cryptology* 30(1):58–151, 2017, §§6.2–6.3, Functionality 6.4, Protocol 6.5 and Theorem 6.6, pp. 99–108 ([DOI 10.1007/s00145-015-9214-4](https://doi.org/10.1007/s00145-015-9214-4)).
