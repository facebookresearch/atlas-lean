# Rabin–Ben-Or theorem: statistically secure multiparty computation with honest majority ($t < n/2$)

Assuming pairwise private channels and a broadcast channel, unconditional (information-theoretic) active security with guaranteed output delivery for general multiparty computation holds up to the honest-majority threshold $t < n/2$, surpassing the perfect-security $t < n/3$ barrier of BGW.

**Theorem (Rabin and Ben-Or, 1989).** Let $n \ge 3$ parties communicate over synchronous pairwise private point-to-point channels together with an authenticated broadcast channel, and let $f : (\mathbb{F}_q)^n \to (\mathbb{F}_q)^n$ be any function computed by an arithmetic circuit over a finite field $\mathbb{F}_q$. A protocol achieves *statistical active security with guaranteed output delivery* (error $\le 2^{-\kappa}$) against a malicious adversary corrupting up to $t$ parties if the joint distribution of the adversary's view and all honest parties' outputs is within statistical distance at most $2^{-\kappa}$ of an ideal trusted-party execution in which every honest party always receives its correct output (the adversary cannot force an abort). For every security parameter $\kappa$ and every threshold $t < n/2$, there exists a protocol evaluating $f$ with statistical active security and guaranteed output delivery against any computationally unbounded malicious adversary corrupting up to $t$ parties, with communication and round complexity polynomial in $n$, $\kappa$, and the circuit size/depth of $f$.

## Depends on

The definition of statistical active multiparty computation security with guaranteed output delivery is a statement prerequisite still to be supplied, as listed below.

## Proof depends on

- [Verifiable secret sharing](../verifiable-secret-sharing.md)
- [BGW degree reduction and gate privacy](bgw-degree-reduction.md)

## Expansion

Add a planned definition page for active MPC security with guaranteed output delivery (also used by [the BGW malicious-security theorem](bgw-malicious-security-theorem.md)). Formalize Rabin and Ben-Or's (1989) three-layer protocol stack: (1) information-checking signatures (unconditional pairwise MACs / ICPs authenticated to a designated receiver with broadcast dispute resolution, forgery error $\le 2^{-\kappa}$, Section 2); (2) Weak Secret Sharing (WSS) and Verifiable Secret Sharing (VSS, [verifiable secret sharing](../verifiable-secret-sharing.md)) for threshold $t < n/2$ using degree-$t$ Shamir sharing authenticated by ICPs so the honest majority $\ge t + 1$ always reconstructs the unique secret (Sections 3–4); and (3) secure linear combinations and degree-reduction multiplication gates (Section 5, adapting [BGW degree reduction](bgw-degree-reduction.md) with VSS-verified sub-sharings) to evaluate any arithmetic circuit with guaranteed output delivery.

## Sources

- T. Rabin and M. Ben-Or, "Verifiable secret sharing and multiparty protocols with honest majority", *Proceedings of the 21st Annual ACM Symposium on Theory of Computing (STOC 1989)*, 73–85, Sections 2–5.
