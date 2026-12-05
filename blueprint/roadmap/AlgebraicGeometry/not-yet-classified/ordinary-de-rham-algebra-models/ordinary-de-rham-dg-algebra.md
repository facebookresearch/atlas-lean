# Ordinary de Rham differential graded algebra

Let $R\to B$ be a homomorphism of commutative rings. Set $C^q=\Omega^q_{B/R}$ for $q\ge 0$ and $C^q=0$ for $q<0$, with the ordinary de Rham differential. On this cochain complex itself, exterior multiplication and the scalar unit $R[0]\to C$ make $C$ a unital commutative algebra object for the Koszul braiding on cochain complexes of $R$-modules. Its product on homogeneous forms is exterior wedge and its degree-zero unit is $R\to B$. The underlying cochain comparison to $C$ is the identity.

## Construction

On the tensor summand in bidegree $(i,j)$ use $\alpha\otimes\beta\mapsto\alpha\wedge\beta$. The graded Leibniz rule makes multiplication a cochain map for the tensor differential. The unit is a cochain map because the relative differential kills the image of $R$. The exterior algebra gives associativity and the unit laws. In bidegree $(i,j)$ the Koszul swap contributes $(-1)^{ij}$ and interchanging the wedge factors contributes the same sign, so the product after the swap equals the original product. Summands with a negative index are zero. All the maps are defined on the displayed complex.

## Depends on

- [The relative de Rham complex](../../../RingTheory/not-yet-classified/complex/de-rham-complex.md)
- [Exterior multiplication](../../../RingTheory/not-yet-classified/ordinary-de-rham-algebra-models/wedge.md)

## Proof depends on

- [The relative de Rham differential is uniquely determined on generators](../../../RingTheory/algebras-and-differentials/differentials-and-infinitesimal-lifting/native-de-rham-differential-comparison.md)
- [Anticommutation of decomposable exterior products](../../../LinearAlgebra/multilinear-algebra/tensor-algebras/exterior-algebra/decomposable-exterior-products-anticommute.md)

## Sources

- Illusie, “Complexe de de Rham-Witt et cohomologie cristalline,” Annales scientifiques de l’É.N.S. 12 (1979), 501–661 — [journal edition](https://www.numdam.org/item/ASENS_1979_4_12_4_501_0.pdf), § 0, (3.1.1), p. 534: the nonnegative relative de Rham complex as a unital strictly anticommutative differential graded algebra, with the graded Leibniz rule.
- The Stacks Project, [Algebra, § The de Rham complex, lines 34387–34450](https://github.com/stacks/stacks-project/blob/a04446e57ec1fbc252a871afcec7752fb2807b14/algebra.tex#L34387-L34450), Tags 0FKF and 0FKG: the exterior-power complex, its differential, and vanishing on base scalars. The degree-zero unit is the scalar map in this relative exterior algebra, and the Koszul algebra-object equations are the displayed differential graded algebra identities.
