# Perfect active security of BGW circuit evaluation for t < n/3

Let $\mathbb F$ be a finite field with $|\mathbb F|>n$, let $0\le t<n/3$,
and let an arithmetic circuit $C$ over $\mathbb F$ compute an $n$-party
functionality $f:\mathbb F^n\to\mathbb F^n$.

Protocol 7.1 perfectly securely computes $f$ against every static malicious
adversary corrupting at most $t$ parties in the hybrid model with ideal calls
to verifiable secret sharing and shared multiplication.  It shares the inputs,
evaluates linear gates locally, invokes ideal shared multiplication at product
gates, and reconstructs each output by Reed–Solomon decoding.

## Depends on

- [Perfect security against static malicious adversaries](../perfect-malicious-security.md)
- [Perfect security of bivariate BGW verifiable secret sharing](bgw-bivariate-vss-security.md)
- [Perfect security of BGW shared multiplication](bgw-shared-multiplication-security.md)
- [Robust Shamir reconstruction against malicious parties via Reed–Solomon decoding](bgw-malicious-reed-solomon-reconstruction.md)

## Sources

- Gilad Asharov and Yehuda Lindell, "A Full Proof of the BGW Protocol for Perfectly Secure Multiparty Computation", *Journal of Cryptology* 30(1):58–151, 2017, §7.1, Protocol 7.1 and Theorem 7.2, pp. 142–145 ([DOI 10.1007/s00145-015-9214-4](https://doi.org/10.1007/s00145-015-9214-4)).
