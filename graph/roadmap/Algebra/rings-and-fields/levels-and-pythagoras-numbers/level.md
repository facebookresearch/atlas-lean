# Level of a field or ring

Let $A$ be a commutative ring with identity in which $2$ is a unit. Its **level** $s(A)$ is the least positive integer $n$ for which there exist $a_1,\ldots,a_n\in A$ with

$$a_1^2+\cdots+a_n^2=-1.$$

If there is no such $n$, put $s(A)=\infty$. For fields this convention applies when the characteristic is different from two. A field in this setting is called nonreal when its level is finite and formally real when its level is infinite.

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../commutative-ring-with-identity.md)
- [Field](../field.md)

## Proof depends on

None; this is a definition.

## Expansion

The local numerical prerequisite is representation by a prescribed positive number of squares, rather than just membership in the set of sums of squares.

## Related results

- [Finite sums of squares](https://github.com/facebookresearch/atlas-lean/blob/5c6b2a42fdac92ef2c880ff8a92d8f00a78a20e2/graph/roadmap/Algebra/rings-and-fields/sums-of-squares-and-orderable-fields/sum-of-squares.md)
- [The minus-one test for semireality](https://github.com/facebookresearch/atlas-lean/blob/5c6b2a42fdac92ef2c880ff8a92d8f00a78a20e2/graph/roadmap/Algebra/rings-and-fields/sums-of-squares-and-orderable-fields/minus-one-test.md)

## Sources

- Yong Hu, [*The Pythagoras number and the u-invariant of Laurent series fields in several variables*](https://arxiv.org/pdf/1303.1005v2), arXiv:1303.1005v2, (2.1)–(2.2), pp. 3–4: field definition, terminology and extension to commutative rings with 2 invertible.
- Olivier Benoist, [*Sums of squares in function fields over Henselian local fields*](https://arxiv.org/pdf/1905.11665v2), arXiv:1905.11665v2, introduction, p. 1, for the field invariant and its infinite value.
