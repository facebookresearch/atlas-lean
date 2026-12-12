# Semi-honest security of the millionaires’ comparison tree

Let $q=2^h$ and $\ell=mq$, with integers $m\ge 1$ and $h\ge 0$. With ideal [one-out-of-$2^m$ transfers of bits](block-choice-oblivious-transfer.md) and [AND on Boolean shares](../../signatures-and-protocols/secure-multiparty-computation/semi-honest-mpc-foundations/ot14-shared-multiplication.md), the [perfect-tree protocol](millionaires-comparison-tree.md) securely realizes the [millionaires’ functionality](millionaires-functionality.md) on unsigned $\ell$-bit inputs. Security here is against a static, semi-honest probabilistic polynomial-time adversary corrupting either party at the outset. For every such adversary in the hybrid execution there is a simulator in the ideal interaction with the comparison functionality such that no efficient environment distinguishes the two interactions except with negligible advantage.

## Proof sketch

Rathee et al. point to the uniformity of $P_0$'s less-than and equality masks at every leaf of Algorithm 1. They make this argument with both transfer and shared AND ideal, not for any particular implementation of the two primitives.

## Expansion

The source gives the uniform-mask observation rather than constructing a simulator for each choice of corrupted party. A full simulation argument must account for that party's oracle replies together with its prescribed output share.

## Depends on

- [The perfect-tree millionaires’ protocol](millionaires-comparison-tree.md)
- [Millionaires’ comparison with Boolean-shared output](millionaires-functionality.md)
- [One-out-of-$k$ oblivious transfer of strings](block-choice-oblivious-transfer.md)
- [Shared multiplication of two bits: the ideal AND interface](../../signatures-and-protocols/secure-multiparty-computation/semi-honest-mpc-foundations/ot14-shared-multiplication.md)
- [Two-party security against semi-honest adversaries](../../signatures-and-protocols/secure-multiparty-computation/two-party-security-against-semi-honest.md)
- [Ideal calls in the hybrid model](../../signatures-and-protocols/secure-multiparty-computation/oblivious-transfer-protocols/oblivious-transfer-functionalities.md)

## Proof depends on

- [Reconstruction in the perfect-tree millionaires’ protocol](millionaires-tree-correctness.md)
- [Uniform Boolean shares](../../signatures-and-protocols/secure-multiparty-computation/secret-sharing-schemes/additive-secret-sharing.md)

## Sources

- Deevashwer Rathee et al., [CrypTFlow2: Practical 2-Party Secure Inference](https://doi.org/10.1145/3372297.3417274), ACM CCS 2020. [Author's version, p. 4, §§2.1–2.2.2](https://arxiv.org/pdf/2010.06457v1#page=4) sets the threat model and sharing and transfer conventions; [p. 5, §3.1, “Correctness and security”](https://arxiv.org/pdf/2010.06457v1#page=5) states security in the transfer/AND hybrid.
