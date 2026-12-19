# Perfect active security of the BGW protocol for t < n/3

Let $\mathbb F$ be a finite field with $|\mathbb F|>n$ and let $t<n/3$.
For every $n$-party functionality $f:\mathbb F^n\to\mathbb F^n$, there exists
a protocol in the plain model with synchronous private channels that perfectly
securely computes $f$ against every static malicious adversary corrupting at
most $t$ parties.  The security notion gives guaranteed output delivery to all
honest parties.

## Depends on

- [Perfect security against static malicious adversaries](../perfect-malicious-security.md)
- [Plain-model realization of BGW shared multiplication](bgw-shared-multiplication-plain-security.md)

## Proof depends on

- [Sequential modular composition for corruption-aware perfect security](../sequential-modular-composition.md)
- [Perfect security of bivariate BGW verifiable secret sharing](bgw-bivariate-vss-security.md)
- [Plain-model realization of BGW shared multiplication](bgw-shared-multiplication-plain-security.md)
- [Perfect active security of BGW circuit evaluation for t < n/3](bgw-malicious-circuit-security.md)

## Sources

- Gilad Asharov and Yehuda Lindell, "A Full Proof of the BGW Protocol for Perfectly Secure Multiparty Computation", *Journal of Cryptology* 30(1):58–151, 2017, §7.1, Corollary 7.3 and its proof, p. 145 ([DOI 10.1007/s00145-015-9214-4](https://doi.org/10.1007/s00145-015-9214-4)).
- Michael Ben-Or, Shafi Goldwasser and Avi Wigderson, "Completeness theorems for non-cryptographic fault-tolerant distributed computation", *STOC 1988*, Theorem 3 and "Proof of Theorem 3" ([DOI 10.1145/62212.62213](https://doi.org/10.1145/62212.62213)).
