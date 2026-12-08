# Reidemeister I homotopy invariance of the Khovanov complex

Adding or removing a positive or negative Reidemeister I curl induces an explicit bigraded chain-homotopy equivalence on the Khovanov cochain complex $C^{\bullet, \bullet}(D; R)$.

Let $D$ be an oriented link diagram, $R$ a commutative ring, and let $D_+$ (respectively $D_-$) be obtained from $D$ by inserting a single positive (respectively negative) Reidemeister I curl on an arc.

1. **Positive curl ($D_+$):** Resolving the curl crossing gives $n_+(D_+) = n_+(D) + 1$ and $n_-(D_+) = n_-(D)$, decomposing each cochain group as $C^i(D_+; R) = \bigl(C^i(D; R) \otimes_R A_R\{1\}\bigr) \oplus C^{i-1}(D; R)\{2\}$, with connecting map $m : C^i(D; R) \otimes_R A_R\{1\} \to C^i(D; R)\{2\}$. On the subcomplex where the small curl circle is labeled $1$, $m(x \otimes 1) = x$ is an isomorphism onto $C(D; R)\{2\}$ (preserving quantum degree since $\deg_q(1) + 1 = 2$). Gaussian elimination cancels this contractible summand and leaves the quotient where the curl circle is labeled $X$ (with $\deg_q(X) + 1 = 0$), yielding a bigraded chain-homotopy equivalence $C(D_+; R) \simeq C(D; R)$.
2. **Negative curl ($D_-$):** Resolving the curl crossing gives $n_+(D_-) = n_+(D)$ and $n_-(D_-) = n_-(D) + 1$, decomposing each cochain group as $C^i(D_-; R) = C^{i+1}(D; R)\{-2\} \oplus \bigl(C^i(D; R) \otimes_R A_R\{-1\}\bigr)$, with connecting map $\Delta : C^{i+1}(D; R)\{-2\} \to C^{i+1}(D; R) \otimes_R A_R\{-1\}$. Decomposing $A_R = R \cdot 1 \oplus R \cdot X$, the component of $\Delta$ mapping into the summand where the curl circle carries $X$ is an isomorphism $x \mapsto x \otimes X$ (since $\Delta(1) = 1 \otimes X + X \otimes 1$ and $\Delta(X) = X \otimes X$, with $\deg_q(X) - 1 = -2$). Gaussian elimination cancels this contractible summand and leaves the $1$-labeled summand (with $\deg_q(1) - 1 = 0$), yielding a bigraded chain-homotopy equivalence $C(D_-; R) \simeq C(D; R)$.

## Depends on

- [Khovanov bigraded cochain complex and Khovanov homology](khovanov-bigraded-chain-complex.md)
- [Reidemeister moves and Reidemeister's theorem](../combinatorial-link-polynomials/reidemeister-moves-and-theorem.md)
- [Homotopy equivalence of homological complexes](../../../CategoryTheory/homological-algebra/homotopy-and-derived-categories/chain-homotopy-equivalence.md)

## Proof depends on

- [Khovanov bigraded cochain complex and Khovanov homology](khovanov-bigraded-chain-complex.md)
- [Gaussian elimination lemma for cochain complexes in an additive category](gaussian-elimination-lemma-for-complexes.md)

## Sources

- M. Khovanov, *A categorification of the Jones polynomial*, Duke Math. J. 101 (2000), no. 3, 359-426, Section 5.1, [doi:10.1215/S0012-7094-00-10131-7](https://doi.org/10.1215/S0012-7094-00-10131-7).
- D. Bar-Natan, *On Khovanov's categorification of the Jones polynomial*, Algebr. Geom. Topol. 2 (2002), 337-370, Section 3.5.1, [doi:10.2140/agt.2002.2.337](https://doi.org/10.2140/agt.2002.2.337).
