# The general Kock–Lawvere axiom makes the line microlinear

Let $k$ be a **field**, let $\mathcal E$ be a cartesian closed category with finite
limits, and let $R$ be a commutative $k$-algebra object satisfying Axiom $1_k^W$:
for every Weil algebra $W$ over $k$, the canonical $R$-algebra morphism

$$
R\otimes_k W\longrightarrow R^{\operatorname{Spec}_R(W)}
$$

is an isomorphism. Here $R\otimes_k W$ is the finite-product scalar extension
$R^N$ with the structure constants of the specified basis of $W=k^N$; no ambient
tensor product or colimit is assumed. Then $R$ is microlinear relative to $(k,R)$.
Thus, for every finite limit cone $W\to W_j$ of commutative $k$-algebras whose
vertices are Weil algebras, the comparison

$$
R^{\operatorname{Spec}_R(W)}\longrightarrow
\lim_j R^{\operatorname{Spec}_R(W_j)}
$$

is an isomorphism. The field assumption is part of this statement: in the proof,
scalar extension on finite-dimensional $k$-vector spaces preserves finite limits.

## Depends on

- [Microlinear object](microlinear-object.md)
- [The general Kock–Lawvere axiom](../../kock-lawvere-axiom/spectra-of-weil-algebras/general-kock-lawvere-axiom.md)

## Proof depends on

None.

## Sources

- A. Kock, *Synthetic Differential Geometry*, 2nd ed., London Mathematical Society
  Lecture Note Series 333, Cambridge University Press, 2006, Proposition D.1
  (the implication from Axiom $1_k^W$).
  [Author's copy](https://tildeweb.au.dk/au76680/sdg99.pdf).
