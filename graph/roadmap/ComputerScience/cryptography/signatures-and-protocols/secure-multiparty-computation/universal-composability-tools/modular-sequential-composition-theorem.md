# Modular sequential composition of secure protocols

Canetti proved that a protocol designed with ideal calls to a functionality stays secure when each call is replaced, one at a time, by a protocol that securely evaluates that functionality.

**Theorem (Canetti, 2000).** Fix a number of parties, a corruption model (static corruption of any set in an adversary structure, or adaptive corruption as treated separately in the paper), and a network with secure synchronous channels. Let $f$ and $g$ be functionalities. Let $\pi$ be a protocol in the $f$-hybrid model, in which the parties may make calls to a trusted party computing $f$, under the restriction that calls are made sequentially: at most one call is in progress at a time and no other messages are sent while a call is in progress; since $\pi$ runs in polynomial time it makes polynomially many calls. Let $\rho$ be a protocol that securely evaluates $f$, and let $\pi^\rho$ be the protocol obtained from $\pi$ by replacing each call to $f$ with an execution of $\rho$. If $\pi$ securely evaluates $g$ in the $f$-hybrid model, then $\pi^\rho$ securely evaluates $g$. Here security is the ideal-versus-real definition with auxiliary inputs, in its computational form (indistinguishability for every probabilistic polynomial-time adversary with every auxiliary input), and the theorem holds as well with statistical or perfect indistinguishability in place of computational.

## Expansion

Given a real adversary $\mathcal{A}$ against $\pi^\rho$, construct an adversary $\mathcal{H}$ in the $f$-hybrid model that runs $\mathcal{A}$ and, whenever the protocol would run $\rho$, uses the simulator for $\rho$ to translate between $\mathcal{A}$'s view of $\rho$ and an ideal call to $f$. A hybrid argument over the at most polynomially many sequential calls bounds the difference between the real execution and the hybrid execution by the number of calls times the distinguishing advantage for one call of $\rho$, which is negligible because the number of calls is polynomially bounded and the auxiliary-input formulation allows the rest of the execution to be hard-wired at each step. Finally, the security of $\pi$ in the hybrid model supplies an ideal adversary for $g$. The sequential restriction is essential: for concurrent calls this composition theorem does not apply.

Key unstated prerequisites needed before this node is ready for formalization:

- The ideal-versus-real definition of secure function evaluation with auxiliary input, for static and adaptive corruptions.
- The hybrid model with sequential ideal calls and the composed protocol $\pi^\rho$.
- Hybrid arguments over polynomially many substitutions.

## Depends on

- [Security with abort against malicious adversaries](../security-with-abort-against-malicious.md)

## Proof depends on

- [Security with abort against malicious adversaries](../security-with-abort-against-malicious.md)
- [Composition theorem for semi-honest multiparty protocols](../semi-honest-mpc-foundations/semi-honest-composition-theorem.md)

## Sources

- R. Canetti, "Security and Composition of Multiparty Cryptographic Protocols", J. Cryptology 13(1) (2000), 143–202, [https://doi.org/10.1007/s001459910006](https://doi.org/10.1007/s001459910006) (the modular (sequential) composition theorem for the non-adaptive model and its adaptive counterpart).
