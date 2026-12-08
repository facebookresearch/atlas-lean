# Relative prismatic Frobenius and decalage

Let $(A,I)$ be a bounded prism and $X=\operatorname{Spf}(R)$ a smooth affine $p$-adic formal scheme over $A/I$. Write $\Delta_{R/A}=R\Gamma_\Delta(X/A)$. The $A$-linearization of the prismatic Frobenius factors as

$$
\Delta_{R/A}^{(1)}=\Delta_{R/A}\widehat\otimes^L_{A,\varphi_A}A
\xrightarrow{\ \sim\ }L\eta_I\Delta_{R/A}\longrightarrow\Delta_{R/A}.
$$

The tensor on the left is derived $(p,I)$-completed. The second arrow is the natural map furnished in this prismatic setting.

## Proof sketch

Quasisyntomic descent supplies the filtered Frobenius from the Nygaard filtration on the twist to the $I$-power filtration on $\Delta_{R/A}$. The graded Nygaard comparison makes the source Beilinson-connective, so the filtered connective-cover description gives the lift to $L\eta_I\Delta_{R/A}$. Derived Nakayama tests this lift modulo $I$. The Hodge–Tate comparison and the twisted Bockstein description of $L\eta_I$ modulo $I$ identify the latter complex with the de Rham complex, including its differential. Étale localization and base change reduce to the polynomial case over a crystalline prism, then to $\mathbb Z_p$, where crystalline comparison and the Cartier isomorphism give the equivalence.

## Depends on

- [Prisms](../../../RingTheory/not-yet-classified/bounded-prisms/prism.md)
- [Prismatic cohomology](../../not-yet-classified/relative-prismatic-cohomology/prismatic.md)
- [Prismatic Frobenius](../../not-yet-classified/relative-prismatic-cohomology/frobenius.md)
- [The derived category of an abelian category](../../../CategoryTheory/homological-algebra/homotopy-and-derived-categories/derived-category.md)
- [The ideal decalage cochain functor](decalage-ideal-cochain-functor.md)
- [Derived prismatic cohomology by left Kan extension](derived-prismatic-cohomology.md)

## Proof depends on

- [The relative prismatic Nygaard filtration](relative-prismatic-nygaard-filtration.md)
- [Graded Nygaard comparison in relative prismatic cohomology](smooth-relative-prismatic-nygaard-comparison.md)
- [Relative prismatic cohomology has quasisyntomic descent](relative-prismatic-quasisyntomic-descent.md)
- [Hodge–Tate comparison for smooth relative prismatic cohomology](smooth-prismatic-hodge-tate-comparison.md)
- [The Beilinson t-structure on filtered complexes](beilinson-filtered-t-structure.md)
- [Ideal decalage is filtered connective truncation](filtered-ideal-decalage-identification.md)
- [Derived Delta agrees with smooth prismatic cohomology](derived-prismatic-smooth-comparison.md)
- [Base change for derived prismatic cohomology](derived-prismatic-base-change.md)
- [Crystalline comparison for prismatic cohomology](../../../NumberTheory/algebraic-number-theory/galois-representations/p-adic-hodge-theory/crystalline-comparison-for-prismatic-cohomology.md)

## Sources

- B. Bhatt and P. Scholze, *Prisms and prismatic cohomology*, Ann. of Math. **196** (2022), 1135–1275 — [published article](https://annals.math.princeton.edu/2022/196-3/p05); [author edition](https://arxiv.org/abs/1905.08229), Theorem 1.16(4) and Theorem 15.3 with its proof (author pp. 8, 103–104).
- B. Bhatt, M. Morrow and P. Scholze, *Integral $p$-adic Hodge theory*, Publ. Math. IHÉS **128** (2018), 219–397 — [published article](https://doi.org/10.1007/s10240-018-0101-9), Proposition 6.12 (the twisted Bockstein complex).
