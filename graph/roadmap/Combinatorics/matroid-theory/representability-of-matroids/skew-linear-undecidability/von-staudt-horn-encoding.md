# Encoding Horn counterexamples by matroid representations

Given a multiplicative universal Horn sentence $H$, one can compute a finite family $\mathcal M_H$ of matroids such that, for any class $\mathcal D$ of division rings, the following are equivalent:

- $H$ fails in some $D\in\mathcal D$ (with $0^{-1}=0$).
- Some $M\in\mathcal M_H$ is representable over some $D\in\mathcal D$.

Thus a decision procedure for representability over at least one member of $\mathcal D$ decides validity of $H$ throughout $\mathcal D$: it returns **valid** exactly when every representability test returns **no**.

To construct the family, keep the premise equations of $H$ and replace failure of the conclusion $A=B$ by the equation $(A-B)y=1$ with $y$ fresh. Split into cases according to which variables are zero. In a zero case set the variable and its inverse to zero; for a nonzero variable $x_i$, replace its inverse by a fresh $z_i$ and impose $x_i z_i=1$. These are polynomial systems in noncommuting variables. Take the union of their von Staudt families. A counterexample and the representation encoding it are over the **same** division ring.

## Depends on

- [Multiplicative universal Horn sentences](multiplicative-horn-sentences.md)
- [Representations of matroids over division rings](../representations-of-matroids-over-division-rings.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Realizing polynomial systems by von Staudt matroids](von-staudt-polynomial-systems.md)
- [Searching a computable list with a computable test](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/computable-list-any.md)

## Sources

- L. Kühne, R. Pendavingh and G. Yashfe, [“Von Staudt constructions for skew-linear and multilinear matroids”](https://doi.org/10.5070/C63160429), *Combinatorial Theory* 3 (2023), no. 1, article 16; Lemma 4.2 and its proof, pp. 12–13 of [arXiv:2012.07361v1](https://arxiv.org/abs/2012.07361v1).
