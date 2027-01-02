# OR composition of Sigma protocols

Let $\Pi_0$ and $\Pi_1$ be [Sigma protocols](../../zero-knowledge-proofs/sigma-protocol.md) for binary relations $R_0 \subseteq Y_0 \times X_0$ and $R_1 \subseteq Y_1 \times X_1$ (written in the order statement, witness), sharing a common finite abelian group $(C, +)$ as challenge space (for instance $C = \{0, 1\}^n$ with bitwise exclusive OR $\oplus$). Assume that $\Pi_0$ and $\Pi_1$ are [complete](../../zero-knowledge-proofs/complete.md) and [perfect special honest-verifier zero knowledge](../../zero-knowledge-proofs/special-hvzk.md) with per-challenge simulators $\mathrm{Sim}_0$ and $\mathrm{Sim}_1$, and that for every statement $y_d \in Y_d$ (whether or not $y_d$ has a witness) and every challenge $c_d \in C$, every transcript in the support of $\mathrm{Sim}_d(y_d, c_d)$ is accepted by $\mathrm{verify}_d$.

Define the **OR-composed Sigma protocol** $\Pi_{\mathrm{OR}}$ for the disjunction relation

$$
R_{\mathrm{OR}} = \{((y_0, y_1), (b, x)) : b \in \{0, 1\} \text{ and } (y_b, x) \in R_b\}
$$

as follows, writing $d = 1 - b$:

- holding statement $(y_0, y_1)$ and witness $(b, x)$ with $(y_b, x) \in R_b$, the prover draws a uniformly random sub-challenge $c_d \in C$, draws $(t_d, z_d) \leftarrow \mathrm{Sim}_d(y_d, c_d)$, independently draws prover coins $k_b$ for $\Pi_b$ to form $t_b = \mathrm{commit}_b(y_b, x, k_b)$, and sends $(t_0, t_1)$;
- on receiving the verifier's challenge $c \in C$, the prover sets $c_b = c - c_d$ (so $c_0 + c_1 = c$; for $C = \{0, 1\}^n$, $c_b = c \oplus c_d$), computes $z_b = \mathrm{respond}_b(y_b, x, k_b, c_b)$, and sends $(c_0, z_0, z_1)$;
- the verifier sets $c_1 = c - c_0$ and accepts when both $\mathrm{verify}_0(y_0, t_0, c_0, z_0)$ and $\mathrm{verify}_1(y_1, t_1, c_1, z_1)$ accept.

Then $\Pi_{\mathrm{OR}}$ is a Sigma protocol for $R_{\mathrm{OR}}$ satisfying:

1. **Completeness:** $\Pi_{\mathrm{OR}}$ is [complete](../../zero-knowledge-proofs/complete.md).
2. **Special soundness and knowledge soundness:** if $\Pi_0$ and $\Pi_1$ are [special sound](../../zero-knowledge-proofs/special-sound.md) with extractors $\mathrm{ext}_0$ and $\mathrm{ext}_1$, then $\Pi_{\mathrm{OR}}$ is special sound: given two accepting transcripts $((t_0, t_1), c, (c_0, z_0, z_1))$ and $((t_0, t_1), c', (c_0', z_0', z_1'))$ with $c \ne c'$, the extractor runs $\mathrm{ext}_0$ when $c_0 \ne c_0'$ and $\mathrm{ext}_1$ otherwise, and it outputs a witness $(b, x)$ for $R_{\mathrm{OR}}$. If moreover both protocols have [efficient special soundness](../../sigma-protocols-and-fiat-shamir/sigma-protocol-theory/efficient-sigma-protocol-notions.md) and $|C|$ is superpolynomially large, then $\Pi_{\mathrm{OR}}$ has [knowledge soundness](../knowledge-soundness.md) with knowledge error $1/|C|$, by the page on [special-sound Sigma protocols as proofs of knowledge](../../sigma-protocols-and-fiat-shamir/sigma-protocol-theory/sigma-protocol-proof-of-knowledge.md).
3. **Perfect special HVZK:** $\Pi_{\mathrm{OR}}$ is [perfect special honest-verifier zero knowledge](../../zero-knowledge-proofs/special-hvzk.md) with the simulator $\mathrm{Sim}_{\mathrm{OR}}((y_0, y_1), c)$ that samples $c_0 \in C$ uniformly, sets $c_1 = c - c_0$, independently draws $(t_0, z_0) \leftarrow \mathrm{Sim}_0(y_0, c_0)$ and $(t_1, z_1) \leftarrow \mathrm{Sim}_1(y_1, c_1)$, and outputs $((t_0, t_1), (c_0, z_0, z_1))$.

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

A good expansion checks the construction and the three statements against §19.7.2 and Theorem 19.18 of the first source cited below, where the challenges are bit strings of one length with exclusive or, and where the simulator is required to give accepting transcripts for every statement. It then gives pages to:

- the choice of a component whose two sub-challenges differ, which gives the extractor;
- the equality of the distributions of the honest and the simulated transcripts, for each challenge.

## Sources

The main result is derived here, for challenges in any finite abelian group. The following sources are credited for the construction only, the first one for bit strings.

- D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.4, September 2017, <https://crypto.stanford.edu/~dabo/cryptobook/BonehShoup_0_4.pdf>, §19.7.2, Theorem 19.18 (not read; unverified).
- R. Cramer, I. Damgård, and B. Schoenmakers, "Proofs of partial knowledge and simplified design of witness hiding protocols", *CRYPTO 1994*, LNCS 839, Springer, 1994, pp. 174–187 (not read; unverified).
