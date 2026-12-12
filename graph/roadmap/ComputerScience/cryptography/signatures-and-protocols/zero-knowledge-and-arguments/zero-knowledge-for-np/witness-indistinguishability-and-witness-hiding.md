# Witness indistinguishable and witness hiding protocols

Feige and Shamir introduced witness indistinguishability and witness hiding, showed that witness indistinguishability survives parallel and concurrent composition, and showed that it implies witness hiding when instances have two independent witnesses.

**Theorem (Feige–Shamir, 1990).** Let $R$ be an NP relation. A proof system for $R$ is witness indistinguishable if for every probabilistic polynomial-time verifier $V^*$, every auxiliary input, every $x$ and every two witnesses $w_1, w_2$ for $x$, the views of $V^*$ interacting with the prover using $w_1$ and using $w_2$ are computationally indistinguishable. (a) Every zero-knowledge proof system is witness indistinguishable, and witness indistinguishability is preserved under polynomially many parallel or concurrent executions. (b) Let $G$ be a probabilistic polynomial-time sampler outputting pairs $(x, w)$ with $(x, w) \in R$ such that $R$ is hard on $G$: no probabilistic polynomial-time algorithm given $x$ finds a witness for $x$ with non-negligible probability. Define the relation $R_2 = \{((x_1, x_2), w) : (x_1, w) \in R \text{ or } (x_2, w) \in R\}$ and the sampler $G_2$ that draws $(x_1, w_1), (x_2, w_2)$ independently from $G$ and gives the prover $(x_1, x_2)$ together with $w_b$ for a uniform $b$. Then every witness-indistinguishable proof for $R_2$ is witness hiding on $G_2$: every probabilistic polynomial-time verifier, after interacting with the prover on a sample of $G_2$, outputs a witness for $(x_1, x_2)$ in $R_2$ with only negligible probability.

## Expansion

For (a), a hybrid argument over the executions shows that changing the witness one execution at a time is undetectable, which works for any scheduling because each step fixes the other executions using the auxiliary input. For (b), suppose $V^*$ outputs an $R_2$-witness with probability $p$. Given a challenge $x$ from $G$, the reduction draws $(x', w')$ from $G$, places $x$ and $x'$ in random order, and runs the prover with witness $w'$. By witness indistinguishability, the verifier's view, and therefore the probability that its output is a witness for the position holding $x$, changes only negligibly compared with the case in which the prover used the witness for the other position; by symmetry, the output is a witness for the challenge position with probability at least about $p/2$, which contradicts the hardness of $R$ on $G$ unless $p$ is negligible.

Key unstated prerequisites needed before this node is ready for formalization:

- Witness indistinguishability with auxiliary input and its closure under parallel and concurrent composition.
- Hard instance samplers for NP relations and the OR-composition relation $R_2$.
- Witness hiding as a property of a proof system with respect to an instance distribution.

## Depends on

- [Zero-knowledge interactive proofs](../zero-knowledge-interactive-proofs.md)

## Proof depends on

- [Zero-knowledge interactive proofs](../zero-knowledge-interactive-proofs.md)
- [Goldreich–Micali–Wigderson: zero-knowledge proofs for NP from one-way functions](../../commitment-schemes/commitments-and-zero-knowledge-for-np/gmw-zero-knowledge-for-np.md)

## Sources

- U. Feige and A. Shamir, "Witness indistinguishable and witness hiding protocols", Proc. 22nd ACM STOC (1990), 416–426, [https://doi.org/10.1145/100216.100272](https://doi.org/10.1145/100216.100272) (the definitions of witness indistinguishability and witness hiding, the composition theorem, and the theorem deriving witness hiding from witness indistinguishability for two independent hard instances).
