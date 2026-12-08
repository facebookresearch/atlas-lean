# Mirror duality and disjoint-union Künneth formula for Khovanov homology

Mirror reflection dualizes the Khovanov cochain complex and negates both bidegrees over fields, while disjoint union corresponds to the graded tensor product of Khovanov complexes.

Let $D, D_1, D_2$ be oriented link diagrams representing smooth oriented links $L, L_1, L_2$ in $\mathbb{R}^3$, and let $\overline{D}$ be the mirror-image diagram representing $\overline{L}$.

1. **Chain-level mirror duality:** Reversing $0$- and $1$-smoothings at every crossing identifies $C^{i,j}(\overline{D}; \mathbb{Z}) \cong \operatorname{Hom}_{\mathbb{Z}}\bigl(C^{-i,-j}(D; \mathbb{Z}), \mathbb{Z}\bigr)$ as cochain complexes (via the Frobenius duality pairing $A \cong A^*$ swapping $1$ and $X$, which dualizes $m$ to $\Delta$ and $\Delta$ to $m$).
2. **Homological mirror duality:** By the universal coefficient theorem over $\mathbb{Z}$, for every $(i, j) \in \mathbb{Z}^2$,

$$
\operatorname{Kh}^{i,j}(\overline{L}; \mathbb{Z}) \cong \operatorname{Hom}_{\mathbb{Z}}\bigl(\operatorname{Kh}^{-i,-j}(L; \mathbb{Z}), \mathbb{Z}\bigr) \oplus \operatorname{Ext}^1_{\mathbb{Z}}\bigl(\operatorname{Kh}^{-i+1,-j}(L; \mathbb{Z}), \mathbb{Z}\bigr),
$$

and over any field $\mathbb{F}$ (in particular $\mathbb{F} = \mathbb{Q}$),

$$
\operatorname{Kh}^{i,j}(\overline{L}; \mathbb{F}) \cong \operatorname{Kh}^{-i,-j}(L; \mathbb{F})^* \cong \operatorname{Kh}^{-i,-j}(L; \mathbb{F}).
$$

3. **Disjoint union:** There is a canonical isomorphism of bigraded cochain complexes $C(D_1 \sqcup D_2; R) \cong C(D_1; R) \otimes_R C(D_2; R)$, inducing over any field $\mathbb{F}$ the Künneth isomorphism $\operatorname{Kh}^{i,j}(L_1 \sqcup L_2; \mathbb{F}) \cong \bigoplus_{i_1 + i_2 = i,\, j_1 + j_2 = j} \operatorname{Kh}^{i_1, j_1}(L_1; \mathbb{F}) \otimes_{\mathbb{F}} \operatorname{Kh}^{i_2, j_2}(L_2; \mathbb{F})$.

## Depends on

- [Ambient-isotopy invariance of Khovanov homology](khovanov-homology-link-invariance.md)
- [Reflection in the $xy$-plane](../knots-links-and-ambient-isotopy/reflect-z.md)
- [Tensor product of homological complexes](../../../CategoryTheory/homological-algebra/complexes-and-homology/tensor-product-chain-complexes.md)

## Proof depends on

- [Khovanov bigraded cochain complex and Khovanov homology](khovanov-bigraded-chain-complex.md)
- [Khovanov's graded rank-two Frobenius algebra](khovanov-graded-frobenius-algebra.md)
- [Tensor product of homological complexes](../../../CategoryTheory/homological-algebra/complexes-and-homology/tensor-product-chain-complexes.md)

## Sources

- M. Khovanov, *A categorification of the Jones polynomial*, Duke Math. J. 101 (2000), no. 3, 359-426, Section 7.3, Corollary 11 and Proposition 32, [doi:10.1215/S0012-7094-00-10131-7](https://doi.org/10.1215/S0012-7094-00-10131-7).
- D. Bar-Natan, *On Khovanov's categorification of the Jones polynomial*, Algebr. Geom. Topol. 2 (2002), 337-370, Section 3.3, [doi:10.2140/agt.2002.2.337](https://doi.org/10.2140/agt.2002.2.337).
