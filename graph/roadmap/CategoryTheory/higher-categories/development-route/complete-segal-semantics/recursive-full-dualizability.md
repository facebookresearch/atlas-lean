# Recursive full dualizability on actual cells

Let $N$ and $n$ be nonnegative integers with $n\le N$. Fix an object $x$ of a
symmetric monoidal $(\infty,N)$-category $C$ in the fibrant complete $N$-fold
Segal presentation. Write $A_r$ for
[recursive adjunctibility](recursive-adjunctibility.md) at remaining depth $r$.

Set $\mathrm{FD}_0(C,x)$ to true by convention, even at $N=0$. This asks for no
tensor inverse. For $n>0$, define $\mathrm{FD}_n(C,x)$ to mean that there is
a [duality witness](gamma-object-duality.md) for $x$ with dual $d$, unit $u$,
evaluation $e:d\otimes x\to u$ and coevaluation $c:u\to x\otimes d$ such that

$$
A_{n-1}(e)\quad\text{and}\quad A_{n-1}(c).
$$

Use the actual tensor and unit witnesses and both snake identifications: the
composites $(1_x\otimes e)\circ(c\otimes 1_x)$ and $(e\otimes 1_d)\circ(1_d\otimes c)$,
with unit and associativity comparisons, represent $1_x$ and $1_d$ respectively.
Apply the two tests to the very arrows in these composites.

At depth one only the duality data are required. Depth two asks for the two
strings of iterated left and right adjoints of **each** of $e$ and $c$. At depth
three every unit and counit in those strings must itself have iterated left and
right adjoints in its own hom object, including all four branches at each root.
Each case applies only when $n\le N$.

Full dualizability of $x$ means $\mathrm{FD}_N(C,x)$. This is a condition on one
object, not the [duals condition on the whole target](target-duals-predicate.md).

## Depends on

- [Complete multi-fold Segal model structures](../../../../Topology/simplicial-homotopy-theory/development-route/multi-fold-segal-models.md)
- [All-arity symmetric monoidal higher functor semantics](gamma-strong-functors.md)
- [Minimal Γ-operations for object duality](gamma-object-duality.md)
- [Recursive hom objects and parallel cells](recursive-hom-objects.md)
- [Actual adjunctions and walking-adjunction comparisons](adjunction-walking-comparison.md)
- [Recursive adjunctibility of a cell](recursive-adjunctibility.md)
- [Duals predicates on higher categorical cells](target-duals-predicate.md)

## Proof depends on

For the comparison of duality choices in the monoidal homotopy category:

- [The dual comparison preserves coevaluation](../../../monoidal-categories/traced-categories-and-the-int-construction/symmetric-traces-and-dual-comparisons/coevaluation-comp-right-dual-iso.md)
- [The dual comparison preserves evaluation](../../../monoidal-categories/traced-categories-and-the-int-construction/symmetric-traces-and-dual-comparisons/right-dual-iso-comp-evaluation.md)
- [Uniqueness of the dual comparison](../../../monoidal-categories/traced-categories-and-the-int-construction/symmetric-traces-and-dual-comparisons/right-dual-iso-hom-unique.md)

## Sources

- T. Johnson-Freyd and C. Scheimbauer, [*(Op)lax natural transformations, twisted quantum field theories, and “even higher” Morita categories*](https://arxiv.org/pdf/1502.06526v3), *Advances in Mathematics* 307 (2017), author version v3, Definitions 6.3 and 6.10, §7 immediately before Theorem 7.6 (p. 37) for positive depth and Remark 7.8 (p. 38) for the distinction between $n$ and $N$.
- J. Lurie, [*On the Classification of Topological Field Theories*](https://intlpress.com/site/pub/files/_fulltext/journals/cdm/2008/2008/0001/CDM-2008-2008-0001-a003.pdf), *Current Developments in Mathematics* 2008, Definition 2.3.1, Remarks 2.3.2–3, Definition 2.3.5 and Example 2.3.7 (pp. 179–182) for the snake, symmetry and adjunction conventions; Example 2.3.18 (p. 185) for the separate invertibility condition and Example 2.3.24 (p. 186) for height one.
