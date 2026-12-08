# Transparent polynomial commitments from inner-product arguments

Combining a Pedersen-style vector commitment to polynomial coefficients with a public-vector inner-product argument and a post-commitment rescaling challenge yields a transparent, knowledge-extractable polynomial commitment scheme.

Let $\mathbb{G}$ be a prime-order group of order $p \ge 11$ and let $d + 1 = 2^k$ ($k \ge 1$). Sample public independent generators $\vec{g} = (g_0, \dots, g_d) \in (\mathbb{G} \setminus \{1\})^{d+1}$ and $u \in \mathbb{G} \setminus \{1\}$ transparently (with no secret trapdoor). Commit to a polynomial $f(X) = \sum_{i=0}^d f_i X^i \in \mathbb{F}_p[X]$ by $C = \vec{g}^{\vec{f}} = \prod_{i=0}^d g_i^{f_i}$. To prove $f(z) = y$ at $z \in \mathbb{F}_p$ (Bünz–Chiesa–Mishra–Spooner $\mathsf{PC}_{\mathrm{DL}}$), after receiving $(C, z, y)$ the verifier sends a fresh uniform nonzero challenge $\xi \leftarrow \mathbb{F}_p^\times$, sets $U = u^\xi$, $P = C \cdot U^y$, and $\vec{z} = (1, z, z^2, \dots, z^d)$, and runs the $k$-round public-right-vector folding protocol where in each round the prover sends $L = \vec{g}_R^{\vec{a}_L} U^{\langle \vec{a}_L, \vec{z}_R \rangle}$ and $R = \vec{g}_L^{\vec{a}_R} U^{\langle \vec{a}_R, \vec{z}_L \rangle}$, the verifier sends $x \leftarrow \mathbb{F}_p^\times$, and both fold $\vec{g}' = \vec{g}_L^{x^{-1}} \circ \vec{g}_R^x$, $\vec{z}' = x^{-1} \vec{z}_L + x \vec{z}_R$, $P' = L^{x^2} P R^{x^{-2}}$ (with final check $P_0 = g_0^{a_0} U^{a_0 z_0}$).

**Theorem (Bootle et al.; Bünz–Chiesa–Mishra–Spooner).** Under the discrete logarithm assumption in $\mathbb{G}$, the resulting transparent scheme $\mathsf{PC}_{\mathrm{DL}}$ for degree-$\le d$ univariate polynomials satisfies:

1. Perfect completeness and $2k + 1 = O(\log d)$ proof size (no $\vec{h}$ generator needed);
2. Computational polynomial binding under discrete logarithm;
3. Witness-extended emulation (knowledge soundness) for evaluation openings: rewinding the folding rounds and the post-commitment rescaling challenge $\xi$ extracts $\vec{f} \in \mathbb{F}_p^{d+1}$ with $C = \vec{g}^{\vec{f}}$ and $f(z) = y$ (hiding is obtained by adding a Pedersen blinding generator as in Bootle et al. and Bulletproofs).

## Proof sketch

Completeness follows by the exact same folding algebra as IPA with public right vector $\vec{z}$. Binding follows from Pedersen vector commitment binding. For knowledge soundness, running the tree extractor on the $k$ folding rounds for a fixed $\xi$ extracts a vector $\vec{a} \in \mathbb{F}_p^{d+1}$ satisfying

$$
C \cdot u^{\xi y} = \vec{g}^{\vec{a}} \cdot u^{\xi \langle \vec{a}, \vec{z} \rangle}.
$$

Rewinding to obtain two accepting executions with distinct challenges $\xi_1 \ne \xi_2$ yields

$$
\vec{g}^{\vec{a}_1 - \vec{a}_2} u^{\xi_1(\langle \vec{a}_1, \vec{z} \rangle - y) - \xi_2(\langle \vec{a}_2, \vec{z} \rangle - y)} = 1.
$$

Under discrete logarithm, this forces $\vec{a}_1 = \vec{a}_2 = \vec{a}$ and $(\xi_1 - \xi_2)(\langle \vec{a}, \vec{z} \rangle - y) = 0$, so $f(z) = \langle \vec{a}, \vec{z} \rangle = y$ and hence $C = \vec{g}^{\vec{a}}$ (blocking $u$-shifted commitments $C = \vec{g}^{\vec{f}} u^{c'}$).

## Depends on

- [Discrete-logarithm inner-product argument (IPA) protocol](inner-product-argument-protocol.md)
- [Tree special soundness and knowledge extractability of IPA](ipa-tree-special-soundness.md)
- [Polynomial commitment schemes](../../polynomial-commitment-schemes.md)

## Proof depends on

- [Algebraic completeness of inner-product argument folding](ipa-folding-completeness.md)
- [Tree special soundness and knowledge extractability of IPA](ipa-tree-special-soundness.md)
- [Binding of Pedersen vector commitments from discrete logarithm](pedersen-vector-commitment-binding.md)
- [Polynomial commitment schemes](../../polynomial-commitment-schemes.md)

## Sources

- B. Bünz, A. Chiesa, P. Mishra, and N. Spooner, "Proof-Carrying Data from Accumulation Schemes", *TCC 2020*, LNCS 12550, Appendix A ([IACR ePrint 2020/499](https://eprint.iacr.org/2020/499)).
- J. Bootle, A. Cerulli, P. Chaidos, J. Groth, and C. Petit, "Efficient Zero-Knowledge Arguments for Arithmetic Circuits in the Discrete Log Setting", *EUROCRYPT 2016*, LNCS 9666, Section 4 ([DOI 10.1007/978-3-662-49896-5_12](https://doi.org/10.1007/978-3-662-49896-5_12)).
- B. Bünz, J. Bootle, D. Boneh, A. Poelstra, P. Wuille, and G. Maxwell, "Bulletproofs: Short Proofs for Confidential Transactions and More", *IEEE Symposium on Security and Privacy 2018*, Section 3 ([DOI 10.1109/sp.2018.00020](https://doi.org/10.1109/sp.2018.00020)).
