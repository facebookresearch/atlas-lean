# Circle Borel geometric fixed points recover relative finite Tate

For a prime $p$, let $q:B\mathbb T\to B(\mathbb T/C_p)$ be the quotient map and let $Y$ be any spectrum with continuous circle action. With $U_G$ the underlying Borel functor and $\beta_{\mathbb T}$ its right adjoint for the finite-family circle category, there is a natural equivalence

$$
U_{\mathbb T/C_p}\Phi^{C_p}\beta_{\mathbb T}Y\simeq
\operatorname{cofib}\big(q_!Y\xrightarrow{\mathrm{Nm}_q}q_*Y\big)
=Y^{tC_p}
\quad\text{in }\operatorname{Fun}(B(\mathbb T/C_p),\mathrm{Sp}).
$$

In particular, the map $U_{\mathbb T/C_p}\Phi^{C_p}X\to(U_{\mathbb T}X)^{tC_p}$ is obtained by applying $U_{\mathbb T/C_p}\Phi^{C_p}$ to the unit $X\to\beta_{\mathbb T}U_{\mathbb T}X$. The $\mathbb T/C_p$-action on the right is the one from the quotient map $q$.

## Proof sketch

Use the two strata $1<C_p$ of the genuine circle category. The family $\{1,C_p\}$ is downward closed. Restriction to it carries the Borel right adjoint at the trivial stratum to the Borel right adjoint for this family, and leaves the $C_p$-stratum unchanged. The $C_p$-stratum is $\operatorname{Fun}(B(\mathbb T/C_p),\mathrm{Sp})$ and its gluing from the trivial stratum is $U_{\mathbb T/C_p}\Phi^{C_p}\beta_{\mathbb T}$.

In the two-stratum recollement, the cofiber of the free-to-Borel map lies in the kernel of restriction to the trivial family. On this kernel, geometric and categorical $C_p$-fixed points agree. Evaluating the cofiber at $C_p$ therefore computes the gluing. The first of these extensions has $C_p$-fixed points $q_!Y$ and the second $q_*Y$, with transport over $B(\mathbb T/C_p)$. The free-to-Borel map identifies with the relative norm in the recollement calculation. There is only one proper subgroup of $C_p$, so the free term uses the ordinary finite-fiber norm, with the Kan extensions and the norm formed over the quotient rather than after forgetting it. This describes the map of extensions over the quotient, so the cofiber retains the original residual action. The unit of the recollement gives the transformation in the statement.

## Depends on

- [Geometric fixed points in the selected circle universe](selected-circle-universe-geometric-fixed-model.md)
- [Borel completion of finite-family circle spectra](finite-family-circle-borel-completion.md)
- [The relative norm of a normal finite subgroup](../../../../homotopy-theory/equivariant-homotopy-theory/tate-constructions/relative-normal-subgroup-norm.md)
- [The relative Tate spectrum of a normal finite subgroup](../../../../homotopy-theory/equivariant-homotopy-theory/tate-constructions/relative-normal-subgroup-tate-spectrum.md)
- [Relative homotopy orbits of a normal finite subgroup](../../../../homotopy-theory/equivariant-homotopy-theory/tate-constructions/relative-normal-subgroup-homotopy-orbits.md)
- [Relative homotopy fixed points of a normal finite subgroup](../../../../homotopy-theory/equivariant-homotopy-theory/tate-constructions/relative-normal-subgroup-homotopy-fixed-points.md)

## Proof depends on

- [The genuine norm has the homotopy norm as its Borel composite](../genuine-tc-comparisons/genuine-norm-borel-compatibility.md)

## Expansion

Identify the finite-family Borel and geometric constructions in the orthogonal universe with the two-stratum adjoints, including the comparison of the free-to-Borel map with $\mathrm{Nm}_q$ before forgetting the quotient action.

## Sources

- David Ayala, Aaron Mazel-Gee and Nick Rozenblyum, *Stratified Noncommutative Geometry*, Mem. Amer. Math. Soc. 297 (2024), no. 1485 — [published monograph](https://doi.org/10.1090/memo/1485), Theorem 5.1.27, Observation 5.2.1 and Definition 5.2.3.
- Benjamin Antieau and Thomas Nikolaus, *Cartier modules and cyclotomic spectra*, J. Amer. Math. Soc. 34 (2021), 1–78 — [published article](https://doi.org/10.1090/jams/951), Example 5.7, the Tate-object definition in §5.2, and proof of Theorem 5.11, pp. 53–56.
- Thomas Nikolaus and Peter Scholze, *On topological cyclic homology*, Acta Mathematica 221 (2018), 203–409 — [published edition](https://doi.org/10.4310/ACTA.2018.v221.n2.a1), Construction I.1.7, Definition I.1.13, Proposition II.2.13 and Lemma II.6.6.
