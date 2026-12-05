# Tensoring a contracted rational complex

If $K$ is an acyclic integer-graded rational cochain complex and $L$ any integer-graded rational cochain complex, the ordinary direct-sum tensor complex $K\otimes_{\mathbb Q}L$ is acyclic. A contraction is $H(k\otimes l)=h(k)\otimes l$ for a contraction $h$ of $K$.

## Proof sketch

Expand $dH+Hd$ on a homogeneous tensor. The terms differentiating $l$ cancel because $|h(k)|=|k|-1$; the other terms are $(dh+hd)(k)\otimes l=k\otimes l$. Extend linearly on the direct sum. Every element uses finitely many tensor components, so no convergence or completed totalization is involved. The contraction proves acyclicity by writing each cocycle as a boundary.

## Depends on

- [Cochain complexes](../../../../../../CategoryTheory/homological-algebra/complexes-and-homology/cochain-complex.md)
- [The balanced tensor complex over an arbitrary ring](../../../../../../CategoryTheory/homological-algebra/complexes-and-homology/balanced-tensor-complex.md)

## Proof depends on

- [Contracting an acyclic rational cochain complex](acyclic-rational-complex-contraction.md)

## Sources

- Dennis Sullivan, Infinitesimal computations in topology, Publications Mathématiques de l’IHÉS 47 (1977), 269–331 — [source edition](https://www.numdam.org/item/PMIHES_1977__47__269_0.pdf), Proposition 2.3 pp282–283, contracted tensor factors and sign-compatible contraction; §1 p277.
