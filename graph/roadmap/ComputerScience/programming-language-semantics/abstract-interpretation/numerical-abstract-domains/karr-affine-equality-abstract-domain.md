# Karr affine-equality abstract domain

Karr's affine-equality domain abstracts sets of rational state vectors by affine subspaces of $\mathbb{Q}^n$, canonically represented by reduced row-echelon constraint matrices and linked to the concrete powerset by a Galois insertion.

Let $\mathbb{K}$ be a field (primarily $\mathbb{K} = \mathbb{Q}$) and $n \in \mathbb{N}$. The *Karr affine-equality domain* $\mathrm{Aff}(\mathbb{K}^n)$ is the set of all affine subspaces of $\mathbb{K}^n$ together with the empty set $\bot = \emptyset$:

$$
\mathrm{Aff}(\mathbb{K}^n) = \{\emptyset\} \cup \bigl\{\{x \in \mathbb{K}^n \mid A x = b\} \mid m \in \mathbb{N},\; A \in \mathbb{K}^{m \times n},\; b \in \mathbb{K}^m,\; \exists x,\; A x = b\bigr\},
$$

ordered by set inclusion $\subseteq$, with top element $\top = \mathbb{K}^n$.

Using [reduced row-echelon form](../../../../LinearAlgebra/matrix-decompositions/linear-systems-and-gaussian-elimination/gaussian-elimination-and-row-echelon-form/exists-is-reduced-row-echelon-row-equiva.md), each nonempty affine subspace $V \in \mathrm{Aff}(\mathbb{K}^n)$ of codimension $r \in \{0, \dots, n\}$ is represented by its canonical full-row-rank $r \times (n + 1)$ augmented matrix $[A \mid b]$ in reduced row-echelon form (with no pivot in the last column).

The domain is equipped with concretization $\gamma_{\mathrm{Aff}}(V) = V$, abstraction $\alpha_{\mathrm{Aff}}(S) = \mathrm{aff}(S)$ (the affine hull of $S \subseteq \mathbb{K}^n$, with $\mathrm{aff}(\emptyset) = \emptyset$) forming a [Galois insertion](../../static-analysis/sound-optimal-and-complete-abstractions/sound-optimal-and-complete-abstractions.md) onto the complete lattice $\mathrm{Aff}(\mathbb{K}^n)$, meet given by intersection $V_1 \cap V_2$ (row reduction of stacked equations, returning $\bot$ when an inconsistent row $[0 \cdots 0 \mid 1]$ arises), and join given by affine hull $V_1 \sqcup V_2 = \mathrm{aff}(V_1 \cup V_2)$.

## Depends on

- [Sound, optimal and complete abstractions](../../static-analysis/sound-optimal-and-complete-abstractions/sound-optimal-and-complete-abstractions.md)
- [Existence of the reduced row echelon form](../../../../LinearAlgebra/matrix-decompositions/linear-systems-and-gaussian-elimination/gaussian-elimination-and-row-echelon-form/exists-is-reduced-row-echelon-row-equiva.md)

## Proof depends on

- [Sound, optimal and complete abstractions](../../static-analysis/sound-optimal-and-complete-abstractions/sound-optimal-and-complete-abstractions.md)
- [Existence of the reduced row echelon form](../../../../LinearAlgebra/matrix-decompositions/linear-systems-and-gaussian-elimination/gaussian-elimination-and-row-echelon-form/exists-is-reduced-row-echelon-row-equiva.md)

## Sources

- M. Karr, "Affine relationships among variables of a program", *Acta Informatica* 6(2):133–151, 1976, Sections 2–3, <https://doi.org/10.1007/BF00268497>
- M. Müller-Olm and H. Seidl, "A note on Karr's algorithm", *ICALP 2004*, LNCS 3142, Springer, 2004, pp. 1016–1028, Section 2, <https://doi.org/10.1007/978-3-540-27836-8_85>
