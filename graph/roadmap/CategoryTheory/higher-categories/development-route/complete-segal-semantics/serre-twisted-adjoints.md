# Adjoints of evaluation and coevaluation twisted by the Serre automorphism

Let $C$ be a symmetric monoidal $(\infty,2)$-category in the complete two-fold
Segal presentation. Fix duality data for $x$ with dual $d$, evaluation
$e:d\otimes x\to u$ and coevaluation $c:u\to x\otimes d$, where $u$ is the unit.
Use the symmetry $\beta_{x,d}:x\otimes d\to d\otimes x$ to write evaluation in
Lurie's order, $E=e\circ\beta_{x,d}$. Suppose $E^L\dashv E\dashv E^R$.

There is a self-equivalence $S:x\to x$ (the Serre automorphism) with inverse
$T$ such that

$$
E^R\simeq (S\otimes 1_d)\circ c,\qquad E^L\simeq (T\otimes 1_d)\circ c.
$$

For $m\in\mathbb Z$, use $T$ for negative powers of $S$ and the identity at
zero. Put $E_m=E\circ(S^m\otimes 1_d)$ and $C_m=(S^m\otimes 1_d)\circ c$.
The adjunctions are

$$
C_{-1-m}\dashv E_m\dashv C_{1-m}\qquad(m\in\mathbb Z).
$$

In particular the adjunctions for coevaluation are $E_1\dashv c\dashv E_{-1}$.
Each $p\dashv q$ here, with $p:v\to w$, requires a unit $1_v\Rightarrow q\circ p$
and a counit $p\circ q\Rightarrow 1_w$ satisfying the triangles on both $p$ and $q$
in the homotopy bicategory. The comparisons of arrows are invertible two-cells
there, not equalities of the chosen representatives.

## Depends on

- [Complete multi-fold Segal model structures](../../../../Topology/simplicial-homotopy-theory/development-route/multi-fold-segal-models.md)
- [All-arity symmetric monoidal higher functor semantics](gamma-strong-functors.md)
- [Minimal Γ-operations for object duality](gamma-object-duality.md)
- [Homotopy bicategories of complete two-fold Segal objects](homotopy-bicategory.md)
- [Actual adjunctions and walking-adjunction comparisons](adjunction-walking-comparison.md)
- [Adjunction in a bicategory](../bicategorical-prerequisites/adjunctions.md)
- [Adjoint equivalence in a bicategory](../bicategorical-prerequisites/adjoint-equivalences.md)

## Proof depends on

- [Comparison of adjoints at a fixed cell](adjoint-choice-comparison.md)
- [Mate equivalence in a bicategory](../bicategorical-prerequisites/mates.md)
- [Mates preserve horizontal pasting](../bicategorical-prerequisites/mates-horizontal-pasting.md)
- [Mates preserve vertical pasting](../bicategorical-prerequisites/mates-vertical-pasting.md)

## Sources

- J. Lurie, [*On the Classification of Topological Field Theories*](https://intlpress.com/site/pub/files/_fulltext/journals/cdm/2008/2008/0001/CDM-2008-2008-0001-a003.pdf), *Current Developments in Mathematics* 2008, Definition 2.3.1 and Remark 2.3.2 (pp. 179–180) for switching the duality convention, Definitions 2.3.6 and 2.3.13 (pp. 182, 184) for adjunctions, proof of Proposition 4.2.3 and Remark 4.2.4 (p. 255) for the integer-indexed adjoints and $S$.
