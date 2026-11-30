# Recursive full dualizability on actual cells

Define full dualizability using actual cells in the correct iterated hom objects. For a j-cell with r heights remaining, retain both adjoints, their units/counits, both triangles and recursive adjunctibility of all four unit/counit cells. For an object, retain its monoidal dual and recursively adjunctible evaluation and coevaluation. Keep ambient height, cell height and remaining height separate.

## Depends on

- [Minimal Γ-operations for object duality](gamma-object-duality.md)
- [Actual adjunctions and walking-adjunction comparisons](adjunction-walking-comparison.md)
- [Duals predicates on genuine higher categorical cells](target-duals-predicate.md)

## Expansion

1. Height-zero, one and two reductions and the first higher recursion.
2. The recursive four-branch witness and its correct decreasing-height hom objects.
3. Independence of adjoint, duality and composition choices.
4. Comparison with the Lurie/Schommer-Pries convention.
5. The implication from the target duals predicate to full dualizability of all objects.
6. Mates proofs for any simplification that removes a seemingly redundant branch.

## Recursive object predicate and ambient dimension two

Set FD₀(C, x) = True. At positive height, FDₙ₊₁(C, x) means existence of an actual monoidal duality witness d for x, together with recursive n-fold adjunctibility of both evaluation d ⊗ x → I and coevaluation I → x ⊗ d. Both primitive adjunction trees retain all four unit/counit descendants. The predicate on every object is distinct from the global target-duals predicate.

For a fibrant special Γ target in ambient dimension two, prove the evaluation-only criterion: full dualizability is equivalent to the complete object-duality witness with both snakes and actual left and right adjoints of evaluation. Construct coevaluation’s adjunctions, including their units, counits and both triangles, on the same cells before omitting that separate clause in this two-dimensional comparison. The all-height definition retains both trees.

## References

- Jacob Lurie, [*On the Classification of Topological Field Theories*](https://arxiv.org/abs/0905.0465v1), 2009, the adjoint and dualizability conventions.
- Christopher Schommer-Pries, [*Dualizability in Low-Dimensional Higher Category Theory*](https://arxiv.org/abs/1308.3574v1), 2013.
