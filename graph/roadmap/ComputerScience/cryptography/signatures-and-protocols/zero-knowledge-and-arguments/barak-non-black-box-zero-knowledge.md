# Barak's theorem: constant-round public-coin non-black-box zero-knowledge arguments for NP

Circumventing the Goldreich–Krawczyk impossibility of constant-round public-coin black-box zero knowledge, Barak gave the first non-black-box simulator, constructing a constant-round public-coin zero-knowledge argument for every language in $\mathsf{NP}$.

**Theorem (Barak, 2001/2008).** Assuming the existence of a collision-resistant hash function family secure against circuits of size $n^{\omega(1)}$ (or subexponentially secure CRHFs), every language $L \in \mathsf{NP}$ admits a constant-round, public-coin computational zero-knowledge interactive argument system (with negligible soundness error and strict polynomial-time non-black-box simulation).

In particular, non-black-box simulation strictly expands what is achievable by interactive zero-knowledge protocols compared to black-box simulation.

## Depends on

- [Every NP language has a computational zero-knowledge proof](zero-knowledge-for-np/computational-zero-knowledge-for-np.md)
- [Kilian's protocol is an argument of knowledge](kilian-and-micali-arguments/kilian-argument-of-knowledge.md)

## Proof depends on

- [Every NP language has a computational zero-knowledge proof](zero-knowledge-for-np/computational-zero-knowledge-for-np.md)
- [Kilian's protocol is an argument of knowledge](kilian-and-micali-arguments/kilian-argument-of-knowledge.md)

## Expansion

Formalize public-coin interactive arguments, non-black-box zero-knowledge simulation (where the simulator receives the explicit code of the malicious verifier $V^*$ rather than mere oracle access), and universal arguments (Barak–Goldreich). Construct Barak's FLS-style protocol for $L \in \mathsf{NP}$: (1) Prover sends a commitment $c$ to $0^n$ using a statistically binding / collapsing commitment via a CRHF; (2) Verifier sends a random challenge string $r \in \{0, 1\}^{2n}$; (3) Prover runs a constant-round public-coin witness-indistinguishable universal argument proving the disjunction "$x \in L$, OR $c$ is a commitment to the description of a bounded-time program $M$ that outputs $r$." Show that a non-black-box simulator commits to the actual verifier code $V^*$ (which predicts $r = V^*(c)$!) and proves the trapdoor branch without knowing an $\mathsf{NP}$ witness, while soundness follows from collision resistance and witness indistinguishability.

## Sources

- B. Barak, "How to go beyond the black-box simulation barrier", *Proceedings of the 42nd Annual IEEE Symposium on Foundations of Computer Science (FOCS 2001)*, 106–115.
- B. Barak and O. Goldreich, "Universal arguments and their applications", *SIAM Journal on Computing* 38(5) (2008), 1661–1694.
