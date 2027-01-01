# The evaluation criterion for full dualizability in dimension two

Let $x$ be an object of a symmetric monoidal $(\infty,2)$-category $C$ presented
by a fibrant complete two-fold Segal space. Then $\mathrm{FD}_2(C,x)$ holds if and
only if there is a duality witness for $x$ with dual $d$ for which evaluation
in the order $x\otimes d\to u$ has a left adjoint and a right adjoint.
Here $u$ is the tensor unit: for evaluation $e:d\otimes x\to u$ in the witness,
the arrow tested is $e\circ\beta_{x,d}$, where $\beta_{x,d}$ is the symmetry.

The witness includes coevaluation and both snakes. The test asks for no
adjoint of coevaluation as an extra hypothesis. Both evaluation adjunctions
include units, counits and the two triangle equations in the homotopy bicategory.

## Depends on

- [Complete multi-fold Segal model structures](../../../../Topology/simplicial-homotopy-theory/development-route/multi-fold-segal-models.md)
- [All-arity symmetric monoidal higher functor semantics](gamma-strong-functors.md)
- [Minimal Γ-operations for object duality](gamma-object-duality.md)
- [Homotopy bicategories of complete two-fold Segal objects](homotopy-bicategory.md)
- [Actual adjunctions and walking-adjunction comparisons](adjunction-walking-comparison.md)
- [Adjunction in a bicategory](../bicategorical-prerequisites/adjunctions.md)
- [Recursive full dualizability on actual cells](recursive-full-dualizability.md)

## Proof depends on

- [Adjoints of evaluation and coevaluation twisted by the Serre automorphism](serre-twisted-adjoints.md)
- [Recursive adjunctibility of a cell](recursive-adjunctibility.md)
- [Adjoint equivalence in a bicategory](../bicategorical-prerequisites/adjoint-equivalences.md)
- [Mate equivalence in a bicategory](../bicategorical-prerequisites/mates.md)
- [Mates preserve horizontal pasting](../bicategorical-prerequisites/mates-horizontal-pasting.md)

## Sources

- J. Lurie, [*On the Classification of Topological Field Theories*](https://intlpress.com/site/pub/files/_fulltext/journals/cdm/2008/2008/0001/CDM-2008-2008-0001-a003.pdf), *Current Developments in Mathematics* 2008, Definition 2.3.1 and Remark 2.3.2 (pp. 179–180), Proposition 4.2.3 and its proof (p. 255).
- T. Johnson-Freyd and C. Scheimbauer, [*(Op)lax natural transformations, twisted quantum field theories, and “even higher” Morita categories*](https://arxiv.org/pdf/1502.06526v3), *Advances in Mathematics* 307 (2017), author version v3, §7 before Theorem 7.6 and Remark 7.8 (pp. 37–38) for the recursive convention at ambient height two.
