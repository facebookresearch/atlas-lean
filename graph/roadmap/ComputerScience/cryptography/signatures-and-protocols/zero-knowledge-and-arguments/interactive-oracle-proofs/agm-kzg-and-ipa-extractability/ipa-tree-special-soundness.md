# Tree special soundness and knowledge extractability of IPA

The logarithmic-round discrete-logarithm inner-product argument has $(4, \dots, 4)$-tree special soundness and witness-extended emulation under the discrete logarithm relation assumption.

Let $\mathbb{G}$ be a prime-order group of order $p \ge 11$ (so $\mathbb{F}_p^\times$ contains at least $4$ elements with pairwise distinct squares, as $(p - 1)/2 \ge 4$) and let $n = 2^k$ with $k \ge 1$. Consider the $k$-round inner-product argument $\mathsf{IPA}$ on generators $(\vec{g}, \vec{h}, u)$ and commitment $P$.

1. (*Tree extraction*) Given a complete $4$-ary tree of $4^k$ accepting transcripts whose $4$ branch challenges $x_1, x_2, x_3, x_4 \in \mathbb{F}_p^\times$ at every internal node have pairwise distinct squares ($x_i^2 \ne x_j^2$ for $i \ne j$), there is a deterministic polynomial-time (in $4^k$ and $n$) extractor that outputs either a valid witness $(\vec{a}, \vec{b}) \in \mathbb{F}_p^n \times \mathbb{F}_p^n$ satisfying the relation $\mathcal{R}_{\mathrm{IPA}}$ for $P$, or a nontrivial discrete-logarithm relation among $(\vec{g}, \vec{h}, u)$.
2. (*Witness-extended emulation*) When $k = O(\log \lambda)$ (so $n = 2^k = \mathrm{poly}(\lambda)$ and note $4^k = n^2 = \mathrm{poly}(\lambda)$), the tree-rewinding lemma yields witness-extended emulation and knowledge soundness for $\mathcal{R}_{\mathrm{IPA}}$ under the discrete logarithm assumption in $\mathbb{G}$.

## Proof sketch

Proceed by induction from the leaves ($n = 1$) to the root ($n = 2^k$). At any internal node with messages $(L, R)$ and $4$ child witnesses $(\vec{a}_i', \vec{b}_i')$ for challenges $x_1, \dots, x_4$ with distinct squares, linear combinations of the $3$-element Vandermonde rows $(x_i^2, 1, x_i^{-2})$ recover committed representations of $L$, $P$, and $R$ over the un-folded generators $(\vec{g}, \vec{h}, u)$: specifically, $P = \vec{g}^{\vec{a}} \vec{h}^{\vec{b}} u^c$ for explicit vectors $(\vec{a}, \vec{b})$ and scalar $c$. Substituting these representations back into the $4$ child folding equations

$$
L^{x_i^2} P R^{x_i^{-2}} = (\vec{g}_i')^{\vec{a}_i'} (\vec{h}_i')^{\vec{b}_i'} u^{\langle \vec{a}_i', \vec{b}_i' \rangle}
$$

either reveals a nontrivial discrete-log relation among $(\vec{g}, \vec{h}, u)$, or forces the coefficients of $(\vec{g}, \vec{h}, u)$ to agree for all $4$ values of $x_i^2$. After clearing the $x^{-2}$ factor, the $u$-exponent identity is a degree-$2$ polynomial in $x^2$ (having coefficients on $x^2$, $1$, and $x^{-2}$), so agreement on $4$ distinct values of $x^2$ forces its coefficients to match identically, yielding $c = \langle \vec{a}, \vec{b} \rangle$. Since $4^k = n^2$ is polynomial in $n$, the general fork/tree-rewinding lemma gives polynomial-time witness-extended emulation.

## Depends on

- [Discrete-logarithm inner-product argument (IPA) protocol](inner-product-argument-protocol.md)
- [Binding of Pedersen vector commitments from discrete logarithm](pedersen-vector-commitment-binding.md)
- [Knowledge soundness](../../knowledge-soundness.md)

## Proof depends on

- [Discrete-logarithm inner-product argument (IPA) protocol](inner-product-argument-protocol.md)
- [Algebraic completeness of inner-product argument folding](ipa-folding-completeness.md)
- [Binding of Pedersen vector commitments from discrete logarithm](pedersen-vector-commitment-binding.md)
- [Knowledge soundness](../../knowledge-soundness.md)

## Sources

- J. Bootle, A. Cerulli, P. Chaidos, J. Groth, and C. Petit, "Efficient Zero-Knowledge Arguments for Arithmetic Circuits in the Discrete Log Setting", *EUROCRYPT 2016*, LNCS 9666, Lemma 1 and Theorem 1 ([DOI 10.1007/978-3-662-49896-5_12](https://doi.org/10.1007/978-3-662-49896-5_12)).
- B. Bünz, J. Bootle, D. Boneh, A. Poelstra, P. Wuille, and G. Maxwell, "Bulletproofs: Short Proofs for Confidential Transactions and More", *IEEE Symposium on Security and Privacy 2018*, Theorem 1 ([DOI 10.1109/sp.2018.00020](https://doi.org/10.1109/sp.2018.00020)).
- T. Attema and R. Cramer, "Compressed $\Sigma$-Protocol Theory and Practical Application to Plug & Play Secure Algorithmics", *CRYPTO 2020*, LNCS 12172 ([DOI 10.1007/978-3-030-56877-1_18](https://doi.org/10.1007/978-3-030-56877-1_18)).
