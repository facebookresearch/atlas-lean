# Realizing a graded Hilbert module as a projection range

Let $B$ be a complex $C^*$-algebra, possibly nonunital, with grading
involution $\sigma$, a complex star automorphism. Let $E$ be a complete
right Hilbert $B$-module with a continuous complex-linear involution
$G_E$ satisfying

$$
G_E(xb)=G_E(x)\sigma(b),\qquad
\langle G_E x,G_E y\rangle_B=\sigma(\langle x,y\rangle_B)
$$

for all $x,y\in E$ and $b\in B$. Suppose that some sequence $(\eta_n)$
in $E$ has the property that the $\eta_n b$, for $n\in\mathbb N$ and
$b\in B$, have dense complex span. There is no $\sigma$-unitality
assumption on $B$; $E$ or $B$ may be zero.

Let $H_B$ be the completion of the finitely supported sequences in $B$
for the norm from $\langle b,c\rangle_B=\sum_n b_n^*c_n$. On the sum
$\widehat H_B=H_B\oplus H_B^{\mathrm{op}}$ use the sum inner product,
its induced norm and the grading $\widehat G(u,v)=(G_Hu,-G_Hv)$, where
$G_H$ acts by $\sigma$ on each coordinate.

The source inventory states that, by restriction of the graded unitary
in Blackadar (*K-Theory for Operator Algebras*, 2nd ed., Theorem 14.6.1)
(not read; unverified) to the first summand, there is a degree-zero
adjointable projection $P$ on $\widehat H_B$
whose range, with the inherited grading and inner product, is unitarily
equivalent to $E$ by a degree-zero map. Explicitly,

$$
P^2=P=P^*,\qquad P\widehat G=\widehat G P,
$$

and there is an adjointable right $B$-linear map
$V:E\longrightarrow\widehat H_B$ with

$$
V^*V=1_E,\qquad \widehat G V=V G_E,\qquad
V(E)=P(\widehat H_B).
$$

Here $1_E$ is the identity operator on $E$.

## Depends on

- [Right Hilbert modules with their given norm](../../representations-and-states/gns-construction/hilbert-cstar-modules-and-weights/norm-compatible-right-cstar-modules.md).
- [Countable generation](../../hilbert-c-star-modules/generation/is-countably-generated.md).
- [Completion of the standard module](../../hilbert-c-star-modules/standard/standard.md).
- [The countably indexed standard module](../../hilbert-c-star-modules/standard/h.md).
- [Hilbert-module direct sum](../../../not-yet-classified/basic/product-2.md).
- [Grading of the coefficient algebra](../../graded-c-star-algebras/grading/cstar-grading.md).
- [Compatible module grading](../../graded-c-star-algebras/module/cstar-module-grading.md).
- [Coordinatewise standard grading](../../hilbert-c-star-modules/standard/standard-2.md).
- [Reversal of a grading](../../graded-c-star-algebras/module/opposite.md).
- [Direct sum grading](../../graded-c-star-algebras/module/prod.md).
- [Adjointable operators](../../hilbert-c-star-modules/adjointable/adjointable-operator.md).
- [Adjointable endomorphisms](../../hilbert-c-star-modules/adjointable/end.md).
- [Degree of a module operator](../../graded-c-star-algebras/module/is-homogeneous-operator.md).
- [Degree-zero unitary equivalences](../../graded-c-star-algebras/module/is-graded-unitary-equiv.md).

## Proof depends on

- [Graded Kasparov stabilization](kasparov-graded-absorption.md).
- [Adjointable inclusion of the first summand](../../../not-yet-classified/basic/inl.md).
- [Composition of adjointable operators](../../hilbert-c-star-modules/adjointable/comp.md).
- [Adjoints of homogeneous operators](../../graded-c-star-algebras/module/adjoint-is-homogeneous-operator.md).

## Sources

- For the graded unitary: Bruce Blackadar, *K-Theory for Operator Algebras*,
  second edition, Cambridge University Press, 1998, Theorem 14.6.1 (not read; unverified).
- [Source inventory, Stabilization scope](../../../../../sources/functional-analysis-operator-k-foundations.md#stabilization-scope),
  second paragraph, for the restriction to the first summand.
- Source check: verify the graded unitary used in this restriction against
  the theorem.
