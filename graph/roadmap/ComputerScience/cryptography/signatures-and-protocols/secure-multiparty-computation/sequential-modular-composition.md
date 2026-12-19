# Sequential modular composition for corruption-aware perfect security

Let each aiding functionality $f_i$ be either an ordinary $n$-party
functionality or a corruption-aware functionality whose auxiliary input is the
fixed set $I$ of corrupted parties.  Let $\pi_g$ be a protocol that is perfectly
secure against a fixed set of at most $t<n$ actively corrupted parties for a
target functionality $g$, ordinary or corruption-aware (with security as in
Definition 6.3), in the
$(f_1,\ldots,f_m)$-hybrid model, with no more than one ideal evaluation call in
each round.  If each $\pi_i$ perfectly securely realizes $f_i$ against the same
class of adversaries, then replacing every ideal call to $f_i$ by a
nonconcurrent execution of $\pi_i$ yields a real-model protocol that perfectly
securely realizes $g$.

For a corruption-aware aiding functionality, the trusted party receives $I$ at
initialization and the simulator relays between its external ideal execution
and the internally simulated hybrid call.  Asharov and Lindell observe that the
proof of Canetti's nonadaptive composition theorem carries over without change;
an ordinary functionality is treated as corruption-aware while ignoring $I$.

## Depends on

- [Perfect security against static malicious adversaries](perfect-malicious-security.md)

## Sources

- Ran Canetti, "Security and Composition of Multiparty Cryptographic Protocols", *Journal of Cryptology* 13(1):143–202, 2000, §4.3, Theorem 5, Definition 6 and Corollary 7, and §4.4, pp. 162–172 ([DOI 10.1007/s001459910006](https://doi.org/10.1007/s001459910006)).
- Gilad Asharov and Yehuda Lindell, "A Full Proof of the BGW Protocol for Perfectly Secure Multiparty Computation", *Journal of Cryptology* 30(1):58–151, 2017, §6.2, Definition 6.3 and "The Hybrid Model and Modular Composition", pp. 101–103 ([DOI 10.1007/s00145-015-9214-4](https://doi.org/10.1007/s00145-015-9214-4)).
