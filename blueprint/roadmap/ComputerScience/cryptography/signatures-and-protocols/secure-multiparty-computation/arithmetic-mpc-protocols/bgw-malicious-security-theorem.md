# Perfect active security of the BGW protocol for t < n/3

Over any finite field of size greater than $n$, the full BGW protocol with bivariate verifiable secret sharing and verified multiplication achieves perfect active security with guaranteed output delivery against any coalition of $t < n/3$ malicious parties.

Let $\mathbb{F}$ be a finite field with $|\mathbb{F}| > n$, let $n \ge 4$ and $0 \le t < n/3$ ($n \ge 3t + 1$), and let $C$ be an arithmetic circuit over $\mathbb{F}$ computing an $n$-party functionality $\mathcal{F}$ over synchronous private point-to-point channels and a broadcast channel.

**Theorem (Ben-Or–Goldwasser–Wigderson; Asharov–Lindell).** There exists an $n$-party protocol $\pi_{\mathrm{BGW}}^{\mathrm{mal}}$ (combining bivariate degree-$t$ verifiable secret sharing for input distribution, linear local evaluation of addition and scalar gates, verifiable multiplication with degree-reduction verification via sub-sharings, and Reed–Solomon error-correcting output reconstruction) that computes $\mathcal{F}$ with *perfect* (information-theoretic, zero-error) security and guaranteed output delivery in the presence of any static malicious adversary corrupting up to $t < n/3$ parties.

## Proof sketch

Construct a simulator in the ideal model with guaranteed output delivery by modular sequential composition (Asharov–Lindell): (1) bivariate symmetric-polynomial VSS commits each party to a unique degree-$t$ input sharing while revealing nothing beyond corrupted shares; (2) verified multiplication proves that each party's re-shared product subshare equals the product of its two input shares (using VSS sub-sharings and complaint resolution with threshold $t < n/3$); and (3) robust Reed–Solomon reconstruction recovers the exact outputs without abort.

## Expansion

Split into: (1) bivariate degree-$t$ symmetric-polynomial BGW verifiable secret sharing and its privacy/commitment proof for $t < n/3$; (2) verifiable polynomial evaluation and BGW multiplication-gate degree-reduction proof against malicious parties; (3) full ideal-world simulator for the composed circuit evaluation; and (4) matching lower bound showing perfect (zero-error) security is impossible for $t \ge n/3$ without setup (whereas statistical security with guaranteed output delivery is achievable for $t < n/2$ with broadcast via Rabin–Ben-Or).

## Depends on

- [Robust Shamir reconstruction against malicious parties via Reed–Solomon decoding](bgw-malicious-reed-solomon-reconstruction.md)
- [BGW degree reduction and gate privacy](bgw-degree-reduction.md)
- [Verifiable secret sharing](../verifiable-secret-sharing.md)

## Proof depends on

- [Robust Shamir reconstruction against malicious parties via Reed–Solomon decoding](bgw-malicious-reed-solomon-reconstruction.md)
- [BGW degree reduction and gate privacy](bgw-degree-reduction.md)
- [Verifiable secret sharing](../verifiable-secret-sharing.md)

## Sources

- G. Asharov and Y. Lindell, "A Full Proof of the BGW Protocol for Perfectly Secure Multiparty Computation", *Journal of Cryptology* 30(1), 2017; Theorem 7.2 in the numbering of the full version, Cryptology ePrint Archive 2011/136 ([DOI 10.1007/s00145-015-9214-4](https://doi.org/10.1007/s00145-015-9214-4)).
- M. Ben-Or, S. Goldwasser, and A. Wigderson, "Completeness theorems for non-cryptographic fault-tolerant distributed computation", *STOC 1988* ([DOI 10.1145/62212.62213](https://doi.org/10.1145/62212.62213)).
