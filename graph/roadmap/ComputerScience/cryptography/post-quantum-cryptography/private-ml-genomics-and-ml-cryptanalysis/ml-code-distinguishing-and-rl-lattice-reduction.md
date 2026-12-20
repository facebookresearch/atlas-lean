# Code-distinguishing problem for ML cryptanalysis and MDP formulation of lattice basis reduction

ML-assisted post-quantum cryptanalysis formalizes two mathematical tasks beyond LWE secret recovery: distinguishing structured Goppa or QC-MDPC public parity-check matrices from random linear codes, and formulating unimodular lattice basis reduction as a Markov decision process minimizing basis potential.

Beyond neural secret-recovery attacks on Learning With Errors, machine learning and reinforcement learning cryptanalysis target two core algebraic hardness assumptions of post-quantum cryptography:

1. **Structured code-distinguishing problem (Goppa and QC-MDPC):** Let $\mathcal{D}_{\mathrm{struct}}$ be the distribution of systematic public parity-check (or generator) matrices $H_{\mathrm{pub}} \in \mathbb{F}_2^{r \times n}$ sampled from a code-based cryptosystem—specifically binary Goppa codes (Classic McEliece) or quasi-cyclic MDPC codes (BIKE)—and let $\mathcal{D}_{\mathrm{rand}}$ be the uniform distribution over full-rank matrices in $\mathbb{F}_2^{r \times n}$ (or quasi-cyclic matrices of the same block structure). A **distinguisher** $A : \mathbb{F}_2^{r \times n} \to \{0, 1\}$ achieves distinguishing advantage

$$
\mathrm{Adv}(A) = \left| \Pr_{H \leftarrow \mathcal{D}_{\mathrm{struct}}}[A(H) = 1] - \Pr_{H \leftarrow \mathcal{D}_{\mathrm{rand}}}[A(H) = 1] \right|.
$$

A non-negligible advantage breaks the indistinguishability assumption underlying Classic McEliece or BIKE; while high-rate Goppa codes admit algebraic distinguishers (Faugère–Gauthier-Umaña–Otmani–Perret–Tillich), neural/Transformer distinguishers empirically probe intermediate rates and structured code families.

2. **Markov decision process (MDP) formulation of lattice basis reduction:** Given a full-rank lattice basis $B \in \mathbb{Z}^{d \times d}$ of determinant $\det(L) = |\det(B)|$, state space $\mathcal{S} = \{U B : U \in \mathrm{GL}_d(\mathbb{Z})\}$ consists of equivalent bases of the same lattice $L$, actions consist of elementary unimodular row operations (size reductions $b_i \leftarrow b_i - q b_j$, adjacent/non-adjacent swaps, and local SVP/BKZ projections), and rewards track monotonic decrease of the **LLL potential** $\log D(B) = \sum_{i=1}^d (d - i + 1) \log \|b_i^*\|_2$ or the first vector norm $\log \|b_1\|_2$ relative to the Gaussian heuristic.

## Depends on

- [Binary Goppa codes](../../public-key/lattice-and-code-based-cryptography/code-and-lattice-based-schemes/mceliece-and-information-set-decoding/binary-goppa-codes.md)
- [Moderate-density parity-check (MDPC) and QC-MDPC codes](../mdpc-code-based-cryptography/mdpc-and-qc-mdpc-codes.md)
- [The Lenstra–Lenstra–Lovász algorithm](../../../algebraic-and-numerical-algorithms/lattice-basis-reduction/the-lenstralenstralovasz-algorithm.md)
- [Transformer secret-recovery attack on LWE with sparse binary secrets](../../public-key/lattice-and-code-based-cryptography/machine-learning-attacks-on-lwe/machine-learning-secret-recovery-attack.md)

## Proof depends on

None.

## Sources

- J.-C. Faugère, V. Gauthier-Umaña, A. Otmani, L. Perret, and J.-P. Tillich, "A distinguisher for high-rate McEliece cryptosystems", *IEEE Transactions on Information Theory* **59** (2013), 6830–6844, [doi:10.1109/TIT.2013.2272036](https://doi.org/10.1109/TIT.2013.2272036).
- M. Malhou, L. Perret, and K. Lauter, "AI for code-based cryptography", in *Selected Areas in Cryptography (SAC 2025)*, Springer, 2025 (IACR ePrint 2025/440, [https://eprint.iacr.org/2025/440](https://eprint.iacr.org/2025/440)).
