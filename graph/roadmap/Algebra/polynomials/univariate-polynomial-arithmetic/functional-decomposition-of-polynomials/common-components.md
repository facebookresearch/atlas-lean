# Common outer and inner components of a composition equality

Let $a,b,c,d$ be nonconstant polynomials over an algebraically closed field $K$ with $a\circ b=c\circ d=f$. Assume $\operatorname{char} K=0$, or $\operatorname{char} K=p>0$ with $p\nmid\deg f$. There are polynomials $g,h,a_0,b_0,c_0,d_0\in K[X]$ such that

$$a=g\circ a_0,\quad c=g\circ c_0,\quad b=b_0\circ h,\quad d=d_0\circ h,\quad a_0\circ b_0=c_0\circ d_0.$$

Their common outer and inner components have degrees

$$\deg g=\gcd(\deg a,\deg c),\qquad \deg h=\gcd(\deg b,\deg d).$$

These are gcds of integers, not gcds of polynomials under multiplication.

## Depends on

- [Field](../../../rings-and-fields/field.md)
- [Every field has an algebraic closure](../../../../FieldTheory/extensions-and-closure/algebraic-closure-existence.md)
- [Substitution of one univariate polynomial into another](composition.md)
- [Natural degree is multiplicative under polynomial composition](degree.md)

## Proof depends on

- [Tower law for degrees of field extensions](../../../../LinearAlgebra/bases-and-dimension/tower-law.md)
- [Subfield](../../../rings-and-fields/subfield.md)
- [Finite subgroups of a cyclic group are determined by their orders](../../../../GroupTheory/group-basics/cyclic-groups/finite-subgroups-of-cyclic-group-determined-by-order.md)

## Expansion

The proof still needs the field-chain description of polynomial decompositions and the index formulas for joins and intersections in Corollary 2.6; the statement uses the gcd of two positive integers.

## Related results

- [The order-reversing Galois correspondence](https://github.com/facebookresearch/atlas-lean/blob/4e8d884b29d6df2ee5a1aa4102bc4f6e56eb01b2/graph/roadmap/FieldTheory/galois-theory/galois-correspondence-and-fixed-fields/finite-galois-correspondence.md)
- [The extension degree given by a reduced rational function](https://github.com/facebookresearch/atlas-lean/blob/26335d3676db5d338a305b7cf88c69d9c0fad60d/graph/roadmap/FieldTheory/transcendental-extensions/luroth-and-rational-function-fields/extension-degree.md)

## Sources

- Michael E. Zieve and Peter Müller, [*On Ritt’s polynomial decomposition theorems*](https://arxiv.org/pdf/0807.3578v1), arXiv:0807.3578v1, §2.2, Lemma 2.8 and proof, p. 8. For the stated algebraically closed fields beyond the complex case, see §5.2, p. 31.
