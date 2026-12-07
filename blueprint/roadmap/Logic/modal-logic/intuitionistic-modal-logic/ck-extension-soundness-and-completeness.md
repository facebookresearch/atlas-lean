# Soundness and strong completeness of the CK axiom extensions

Fix $E\subseteq\{N_\Diamond,C_\Diamond,I_{\Diamond\Box}\}$. Consider the class of CK frames that satisfy the exact correspondence condition for each schema in $E$; there is no condition from a schema not in $E$. For every set $\Gamma$ of formulas and formula $\varphi$,

$$
\Gamma\vdash_E\varphi\quad\Longleftrightarrow\quad
\text{every frame in this class validates }\Gamma\Rightarrow\varphi.
$$

These are the CK forcing clauses with an exploding world, including when all three conditions are imposed. In particular, the result for that selection concerns a different model class than the [standard IK theorem-validity result](ik-soundness-and-completeness.md).

## Proof sketch

Soundness uses the correspondence conditions to validate the extra axioms. The strong completeness proof uses canonical models whose worlds depend on which of $C_\Diamond$ and $I_{\Diamond\Box}$ are present: unrestricted segments, restricted segments of two different kinds in the one-schema cases, or prime theories when both schemata are present. The source first proves completeness using sufficient frame conditions where it can, then passes to the exact correspondence conditions.

## Depends on

- [Hilbert derivability in CK and its axiom extensions](ck-derivability.md)
- [Hilbert derivability in IK, for the additional axiom schemata](ik-derivability.md)
- [CK birelational models and frame validity](ck-birelational-model.md)
- [Frame correspondence for diamond and falsity](n-diamond-correspondence.md)
- [Frame correspondence for diamond and disjunction](c-diamond-correspondence.md)
- [Frame correspondence for the Fischer Servi interaction axiom](i-diamond-box-correspondence.md)

## Proof depends on

- [Soundness and strong completeness of CK](ck-soundness-and-completeness.md)

## Sources

- J. de Groot, I. Shillito and R. Clouston, [*Semantical Analysis of Intuitionistic Modal Logics between CK and IK*](https://doi.org/10.1109/LICS65433.2025.00020), LICS 2025, §V (the axiom correspondences), Theorem VI.1 and Corollary VI.12 (soundness and strong completeness for the exact conditions); [arXiv:2408.00262v3](https://arxiv.org/pdf/2408.00262v3), PDF pp. 5–9.
