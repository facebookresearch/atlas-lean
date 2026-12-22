# Binding of Pedersen vector commitments from discrete logarithm

Multi-generator Pedersen vector commitments over a prime-order group are computationally binding under the discrete logarithm assumption.

Let $\mathbb{G}$ be a cyclic group of prime order $p$ and let $n \ge 1$. Sample $n + 1$ independent uniform generators $(g_1, \dots, g_n, h) \leftarrow (\mathbb{G} \setminus \{1\})^{n+1}$. The *Pedersen vector commitment* to $\vec{a} = (a_1, \dots, a_n) \in \mathbb{F}_p^n$ with blinding factor $r \in \mathbb{F}_p$ is

$$
\mathsf{Com}(\vec{a}; r) = h^r \prod_{i=1}^n g_i^{a_i} \in \mathbb{G}.
$$

**Lemma.** Under the discrete logarithm assumption in $\mathbb{G}$, Pedersen vector commitments are computationally binding: every probabilistic polynomial-time adversary outputs two distinct openings $(\vec{a}, r) \ne (\vec{a}', r')$ with $\mathsf{Com}(\vec{a}; r) = \mathsf{Com}(\vec{a}'; r')$ with negligible probability.

## Proof sketch

Two distinct openings of one commitment give a nontrivial discrete-logarithm relation among $(g_1, \dots, g_n, h)$, and finding such a relation is as hard as computing discrete logarithms (Bootle et al., Sections 2.1–2.2).

## Depends on

- [Pedersen commitment value](../../../../commitment-schemes/pedersen-commitments-perfect-hiding-and-binding/commit-value.md)
- [Discrete-logarithm advantage](../../../../../public-key/hardness-assumptions/dlog-advantage.md)

## Proof depends on

- [Pedersen commitment value](../../../../commitment-schemes/pedersen-commitments-perfect-hiding-and-binding/commit-value.md)
- [Computational binding of Pedersen commitments from the discrete logarithm](../../../../commitment-schemes/pedersen-commitments-perfect-hiding-and-binding/binding-advantage-le.md)
- [Discrete-logarithm advantage](../../../../../public-key/hardness-assumptions/dlog-advantage.md)

## Sources

- J. Bootle, A. Cerulli, P. Chaidos, J. Groth, and C. Petit, "Efficient Zero-Knowledge Arguments for Arithmetic Circuits in the Discrete Log Setting", *EUROCRYPT 2016*, LNCS 9666, Section 2 ([DOI 10.1007/978-3-662-49896-5_12](https://doi.org/10.1007/978-3-662-49896-5_12)).
- B. Bünz, J. Bootle, D. Boneh, A. Poelstra, P. Wuille, and G. Maxwell, "Bulletproofs: Short Proofs for Confidential Transactions and More", *IEEE Symposium on Security and Privacy 2018*, Section 2 ([DOI 10.1109/sp.2018.00020](https://doi.org/10.1109/sp.2018.00020)).
