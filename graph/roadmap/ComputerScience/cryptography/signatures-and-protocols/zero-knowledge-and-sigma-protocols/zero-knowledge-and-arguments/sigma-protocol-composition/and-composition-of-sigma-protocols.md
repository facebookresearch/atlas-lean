# AND composition of Sigma protocols

Let $\Pi_0$ and $\Pi_1$ be [Sigma protocols](../../zero-knowledge-proofs/sigma-protocol.md) for binary relations $R_0 \subseteq Y_0 \times X_0$ and $R_1 \subseteq Y_1 \times X_1$ (written in the order statement, witness), sharing a common finite challenge set $C$, with prover coin spaces $K_0, K_1$, commitment spaces $\mathrm{Cm}_0, \mathrm{Cm}_1$, and response spaces $Z_0, Z_1$.

Define the **AND-composed Sigma protocol** $\Pi_{\mathrm{AND}}$ for the conjunction relation

$$
R_{\mathrm{AND}} = \{((y_0, y_1), (x_0, x_1)) : (y_0, x_0) \in R_0 \text{ and } (y_1, x_1) \in R_1\}
$$

with coin space $K_0 \times K_1$, commitment space $\mathrm{Cm}_0 \times \mathrm{Cm}_1$, challenge set $C$, and response space $Z_0 \times Z_1$ as follows:

- on statement $(y_0, y_1)$, witness $(x_0, x_1)$, and coins $(k_0, k_1)$, the prover sends $(t_0, t_1) = (\mathrm{commit}_0(y_0, x_0, k_0), \mathrm{commit}_1(y_1, x_1, k_1))$;
- on challenge $c \in C$, the prover replies $(z_0, z_1) = (\mathrm{respond}_0(y_0, x_0, k_0, c), \mathrm{respond}_1(y_1, x_1, k_1, c))$;
- the verifier accepts $((t_0, t_1), c, (z_0, z_1))$ on $(y_0, y_1)$ when both $\mathrm{verify}_0(y_0, t_0, c, z_0)$ and $\mathrm{verify}_1(y_1, t_1, c, z_1)$ accept.

Then $\Pi_{\mathrm{AND}}$ is a Sigma protocol for $R_{\mathrm{AND}}$ satisfying:

1. if $\Pi_0$ and $\Pi_1$ are [complete](../../zero-knowledge-proofs/complete.md), then $\Pi_{\mathrm{AND}}$ is complete;
2. if $\Pi_0$ and $\Pi_1$ are [special sound](../../zero-knowledge-proofs/special-sound.md) with extractors $\mathrm{ext}_0$ and $\mathrm{ext}_1$, then $\Pi_{\mathrm{AND}}$ is special sound with the componentwise extractor $\mathrm{ext}_{\mathrm{AND}}((y_0, y_1), (t_0, t_1), c, (z_0, z_1), c', (z_0', z_1')) = (\mathrm{ext}_0(y_0, t_0, c, z_0, c', z_0'), \mathrm{ext}_1(y_1, t_1, c, z_1, c', z_1'))$. If moreover both protocols are complete and have [efficient special soundness](../../sigma-protocols-and-fiat-shamir/sigma-protocol-theory/efficient-sigma-protocol-notions.md) and $|C|$ is superpolynomially large, then $\Pi_{\mathrm{AND}}$ has [knowledge soundness](../knowledge-soundness.md) with knowledge error $1/|C|$, by the page on [special-sound Sigma protocols as proofs of knowledge](../../sigma-protocols-and-fiat-shamir/sigma-protocol-theory/sigma-protocol-proof-of-knowledge.md);
3. if $\Pi_0$ and $\Pi_1$ are [perfect special honest-verifier zero knowledge](../../zero-knowledge-proofs/special-hvzk.md) with per-challenge simulators $\mathrm{Sim}_0$ and $\mathrm{Sim}_1$, then $\Pi_{\mathrm{AND}}$ is perfect special honest-verifier zero knowledge with the simulator that, on $((y_0, y_1), c)$, independently draws $(t_0, z_0) \leftarrow \mathrm{Sim}_0(y_0, c)$ and $(t_1, z_1) \leftarrow \mathrm{Sim}_1(y_1, c)$ and outputs $((t_0, t_1), (z_0, z_1))$.

## Depends on

- [A Sigma protocol](../../zero-knowledge-proofs/sigma-protocol.md)
- [Completeness of a Sigma protocol](../../zero-knowledge-proofs/complete.md)
- [Special soundness of a Sigma protocol](../../zero-knowledge-proofs/special-sound.md)
- [Perfect special honest-verifier zero knowledge](../../zero-knowledge-proofs/special-hvzk.md)
- [Knowledge soundness](../knowledge-soundness.md)
- [Efficient special soundness, efficient special HVZK and computational special HVZK](../../sigma-protocols-and-fiat-shamir/sigma-protocol-theory/efficient-sigma-protocol-notions.md)

## Proof depends on

- [Special-sound Sigma protocols are proofs of knowledge with a PPT rewinding extractor](../../sigma-protocols-and-fiat-shamir/sigma-protocol-theory/sigma-protocol-proof-of-knowledge.md)

## Expansion

A good expansion checks the construction and the three statements against §19.7.1 and Theorem 19.17 of the source cited below, whose knowledge soundness is the property with two transcripts that is called efficient special soundness here. It then gives pages to the extractor and the simulator.

## Sources

The main result is derived here. The following source is credited for the construction only.

- D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.4, September 2017, <https://crypto.stanford.edu/~dabo/cryptobook/BonehShoup_0_4.pdf>, §19.7.1, Theorem 19.17 (not read; unverified).
