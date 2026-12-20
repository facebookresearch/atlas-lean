# Barak's theorem: constant-round public-coin non-black-box zero-knowledge arguments for NP

Circumventing the Goldreich–Krawczyk (1996) impossibility of constant-round public-coin black-box zero knowledge for languages outside $\mathsf{BPP}$, Barak gave the first non-black-box simulator, constructing a constant-round public-coin zero-knowledge argument for every language in $\mathsf{NP}$.

**Theorem (Barak, 2001; Barak and Goldreich, 2008).** Assuming the existence of a standard collision-resistant hash function family (secure against polynomial-size circuits; Barak's 2001 construction originally used $n^{\omega(1)}$-secure CRHFs, weakened to standard CRHFs via universal arguments in Barak and Goldreich, 2008), every language $L \in \mathsf{NP}$ admits a constant-round, public-coin computational zero-knowledge interactive argument system with negligible soundness error and strict polynomial-time non-black-box simulation.

Unless $\mathsf{NP} \subseteq \mathsf{BPP}$, non-black-box simulation strictly expands what is achievable by constant-round public-coin zero-knowledge protocols compared to black-box simulation (Goldreich and Krawczyk, 1996).

## Depends on

- [Interactive arguments](interactive-arguments.md)
- [Zero-knowledge interactive proofs](zero-knowledge-interactive-proofs.md)
- [Collision resistance](../../../security-games/collision-resistant-and-target-collision-resista/collision-resistant.md)

## Proof depends on

- [Kilian's protocol is an argument of knowledge](kilian-and-micali-arguments/kilian-argument-of-knowledge.md)
- [Every NP language has a computational zero-knowledge proof](zero-knowledge-for-np/computational-zero-knowledge-for-np.md)

## Expansion

Formalize public-coin interactive arguments, non-black-box zero-knowledge simulation (where the simulator receives the explicit code of the malicious verifier $V^*$), and universal arguments (Barak and Goldreich, 2008). Construct Barak's protocol for $L \in \mathsf{NP}$: (1) Verifier sends a hash key $h$; (2) Prover sends a statistically binding commitment $c$ to $h(0^n)$; (3) Verifier sends a random challenge string $r \in \{0, 1\}^{2n}$; (4) Prover runs a constant-round public-coin witness-indistinguishable universal argument (built by parallel repetition of a public-coin ZK protocol such as parallel-repeated GMW (building on sequential [computational zero knowledge for NP](zero-knowledge-for-np/computational-zero-knowledge-for-np.md)) together with [Kilian arguments of knowledge](kilian-and-micali-arguments/kilian-argument-of-knowledge.md)) proving the disjunction "$x \in L$, OR $c$ is a commitment to $h(M)$ for a bounded-time program $M$ that outputs $r$." Show that a non-black-box simulator commits to $h(V^*)$ (where $V^*(c) = r$) and proves the trapdoor branch without an $\mathsf{NP}$ witness, while soundness follows from collision resistance and witness indistinguishability.

## Sources

- B. Barak, "How to go beyond the black-box simulation barrier", *Proceedings of the 42nd Annual IEEE Symposium on Foundations of Computer Science (FOCS 2001)*, 106–115.
- B. Barak and O. Goldreich, "Universal arguments and their applications", *SIAM Journal on Computing* 38(5) (2008), 1661–1694.
- O. Goldreich and H. Krawczyk, "On the composition of zero-knowledge proof systems", *SIAM Journal on Computing* 25(1) (1996), 169–192.
