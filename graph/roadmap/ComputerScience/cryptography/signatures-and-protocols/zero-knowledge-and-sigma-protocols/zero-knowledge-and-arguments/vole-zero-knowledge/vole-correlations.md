# VOLE correlations

Let $R$ be a commutative ring and $n$ a natural number. A *VOLE correlation* (vector oblivious linear evaluation) of length $n$ over $R$ consists of the sender's pair $(u, v)$ of vectors in $R^n$ and the receiver's pair $(\Delta, q)$ of a global key $\Delta \in R$ and a vector $q \in R^n$, subject to

$$
q = v + u\,\Delta, \qquad \text{that is,} \qquad q_i = v_i + u_i\,\Delta \ \text{ for every } i.
$$

For $n = 0$ the vectors are empty and only $\Delta$ remains. The sender is the prover and the receiver the verifier in zero-knowledge proofs.

## Sources

- Elette Boyle, Geoffroy Couteau, Niv Gilboa, Yuval Ishai, Lisa Kohl, Peter Rindal and Peter Scholl, "Efficient Two-Round OT Extension and Silent Non-Interactive Secure Computation", Proceedings of the 2019 ACM SIGSAC Conference on Computer and Communications Security (CCS 2019), 2019, pp. 291–308, <https://doi.org/10.1145/3319535.3354255>; §4.1 of the full version, <https://eprint.iacr.org/2019/1159>.
- Carsten Baum et al., "Publicly Verifiable Zero-Knowledge and Post-Quantum Signatures from VOLE-in-the-Head", Advances in Cryptology – CRYPTO 2023, Part V, 2023, pp. 581–615, §1.2, <https://doi.org/10.1007/978-3-031-38554-4_19>.
