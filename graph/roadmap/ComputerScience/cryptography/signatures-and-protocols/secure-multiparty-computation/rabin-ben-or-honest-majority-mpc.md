# Rabin–Ben-Or theorem: statistically secure multiparty computation with honest majority (t < n/2)

Assuming pairwise private channels and a broadcast channel, unconditional (information-theoretic) active security for general multiparty computation holds up to the optimal honest-majority threshold $t < n/2$, surpassing the perfect-security $t < n/3$ barrier of BGW.

**Theorem (Rabin and Ben-Or, 1989).** Let $n \ge 3$ parties communicate over synchronous pairwise private point-to-point channels together with an authenticated broadcast channel, and let $f : (\mathbb{F}_q)^n \to (\mathbb{F}_q)^n$ be any function computed by an arithmetic circuit over a finite field $\mathbb{F}_q$. For every security parameter $\kappa$ and every threshold $t < n/2$, there exists a protocol evaluating $f$ with *statistical active security* (error probability at most $2^{-\kappa}$) and guaranteed output delivery against any computationally unbounded malicious adversary corrupting up to $t$ parties, with communication and round complexity polynomial in $n$, $\kappa$, and the circuit size/depth of $f$.

## Depends on

- [Perfect active security of the BGW protocol for t < n/3](arithmetic-mpc-protocols/bgw-malicious-security-theorem.md)

## Proof depends on

- [Perfect active security of the BGW protocol for t < n/3](arithmetic-mpc-protocols/bgw-malicious-security-theorem.md)

## Expansion

Formalize information-checking signatures (unconditional pairwise MACs / ICPs authenticated to a designated receiver with broadcast dispute resolution) and Weak Secret Sharing (WSS) / Verifiable Secret Sharing (VSS) for threshold $t < n/2$. Build the Rabin–Ben-Or protocol stack: (1) construct information-theoretically secure ICP signatures with forgery error $\le 2^{-\kappa}$; (2) construct $t < n/2$ Verifiable Secret Sharing using degree-$t$ Shamir sharing where each share is authenticated by ICPs held by all parties (so the honest majority $\ge t + 1$ always reconstructs the unique secret without relying on Reed–Solomon error correction); and (3) construct secure linear combinations and degree-reduction multiplication gates via VSS-verified multiplication triples to evaluate any arithmetic circuit with guaranteed output delivery.

## Sources

- T. Rabin and M. Ben-Or, "Verifiable secret sharing and multiparty protocols with honest majority", *Proceedings of the 21st Annual ACM Symposium on Theory of Computing (STOC 1989)*, 73–85.
