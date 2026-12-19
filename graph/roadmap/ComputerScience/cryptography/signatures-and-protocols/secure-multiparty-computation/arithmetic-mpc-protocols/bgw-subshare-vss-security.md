# Perfect security of verifiably sharing shares

Suppose the honest parties' inputs $\beta_j$ are evaluations of one degree-$t$
polynomial $f$.  Functionality 6.7 first receives those honest inputs, chooses
for each honest $P_j$ a random degree-$t$ polynomial $g_j$ with
$g_j(0)=\beta_j=f(\alpha_j)$, and sends the evaluations of these honest
polynomials at every corrupted party's point to the ideal adversary.  Only then
does the adversary choose the corrupted parties' polynomials.  The functionality
replaces an invalid constant term by the required constant polynomial and
returns each party its polynomial and one evaluation of every output polynomial.

For $t<n/3$, Protocol 6.8 perfectly securely realizes this reactive
functionality against static malicious adversaries in the hybrid model for
corruption-aware multiplication by the Reed–Solomon parity-check matrix.

## Depends on

- [Perfect security against static malicious adversaries](../perfect-malicious-security.md)
- [Perfect security of corruption-aware matrix multiplication](bgw-corruption-aware-matrix-multiplication-security.md)
- [Robust Shamir reconstruction against malicious parties via Reed–Solomon decoding](bgw-malicious-reed-solomon-reconstruction.md)

## Sources

- Gilad Asharov and Yehuda Lindell, "A Full Proof of the BGW Protocol for Perfectly Secure Multiparty Computation", *Journal of Cryptology* 30(1):58–151, 2017, §§6.2 and 6.4, Functionality 6.7, Protocol 6.8 and Theorem 6.9, pp. 99–100 and 111–113 ([DOI 10.1007/s00145-015-9214-4](https://doi.org/10.1007/s00145-015-9214-4)).
