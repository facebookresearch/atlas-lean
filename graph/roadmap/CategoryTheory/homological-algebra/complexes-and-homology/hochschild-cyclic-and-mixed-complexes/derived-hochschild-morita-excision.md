# Derived Hochschild homology, Morita invariance, and excision

Let R be a commutative ring and A an associative DG or simplicial R-algebra.
Derived Hochschild homology records the derived interaction of A with its
enveloping algebra. It must also accept a genuine A-bimodule M, preserving the
order of its left and right actions.

The organizing expression is

$$
\mathrm{HH}^{\mathrm{der}}(A/R;M)
  =M\otimes^{\mathbf L}_{A\otimes_R^{\mathbf L}A^{\mathrm{op}}}A.
$$

This expression requires algebra and bimodule models compatible with the derived
enveloping algebra. It uses M as a right module over that algebra and A as a
left module, with the graded action conventions specified in the DG case.
Choosing those models is part of the construction. The
ordinary coefficient bar complex has its own explicit boundary and coefficient
maps; a comparison theorem determines when it computes this derived object.

## Expansion

### Mathematical dependency scaffold

1. Reuse the [coefficient Hochschild bar](the-canonical-coefficient-hochschild-bar/README.md),
   retaining the first and last faces and the ordered coefficient actions. Fix
   the raw DG cyclic bar construction and its internal differential.
2. Construct algebra models and compatible bimodule models. Derived balanced
   tensor and its associativity provide the comparison between the resulting
   enveloping-algebra constructions.
3. Prove independence of the algebra and coefficient models, with identity,
   composition, and coefficient naturality for the actual comparison maps.
4. Construct the mixed structure for the cyclic case M = A and prove that model
   changes respect both the Hochschild boundary and the Connes operator.
5. Derive Morita and excision results from explicit bimodule or ideal data,
   rather than adding an invariance assertion to a chosen complex.

The raw bar construction and algebra models are the inputs to Hochschild
construction. The full set of bar–cobar unit and counit criteria is a separate
comparison problem.

### Ordinary computation

Give a comparison from a suitable ordinary bar complex to the derived object and
state the flatness or cofibrancy conditions under which it is a quasi-isomorphism.
The comparison must retain the specified bimodule. A nonflat algebra over R
requires the derived enveloping algebra even when its ordinary tensor powers are
easy to write down.

For degree zero, recover the coefficient coinvariants M/[A,M] in the ordinary
case. Characterize the comparison on an actual coefficient class. This connects
the derived construction with the
[degree-zero bimodule presentation](degree-zero-hochschild-homology-of-a-genuine-bim/README.md)
without identifying all higher derived groups with an ordinary chain model.

### Morita comparison

Use an A–B bimodule X and a B–A bimodule Y with coherent derived tensor
equivalences

$$
X\otimes_B^{\mathbf L}Y\simeq A,\qquad
Y\otimes_A^{\mathbf L}X\simeq B.
$$

These are inverse bimodule data. Construct the resulting Hochschild comparison
and show that it respects transported coefficients and composition of Morita
contexts. For the cyclic coefficient object, establish compatibility with the
mixed structure and the SBI maps.

Matrix algebras provide a concrete computation: derive the trace and corner
maps from the bimodule context, compare them with their tensor formulas, and
verify their composite on classes. Noncommuting matrix units retain information
about tensor order that a scalar example cannot detect.

### Excision

For an ideal I in A, define relative derived Hochschild homology from the fibre
of the map to A/I. Compare that relative object with the nonunital construction
formed from the unitization R ⋉ I.

A Tor-unitality condition is expressed through the derived augmentation

$$
R\otimes_{R\ltimes I}^{\mathbf L}R\longrightarrow R.
$$

Specify when its invertibility gives the desired excision map. A bar-acyclicity
formulation must be compared with this condition under its actual ground-ring
and model hypotheses. Prove exactness and naturality of the resulting relative
homology sequence, including maps of ideals and of ambient algebras.

### Exit criteria

- Algebra and coefficient replacements produce a choice-independent derived
  object with compatible identity and composition maps.
- Ordinary computation has an explicit comparison and its exact hypotheses.
- Morita maps come from inverse bimodule data and preserve cyclic operations
  whenever the coefficient object has the required mixed structure.
- Excision identifies an actual relative fibre using a stated Tor-unitality or
  justified bar-acyclicity condition.
- Computations include nonflat ground-ring behavior, nonscalar coefficient
  maps, and matrix classes detecting left–right order.

## Depends on

- [The derived category](../../homotopy-and-derived-categories/derived-category-of-an-abelian-category/derived-category.md)
- [Derived balanced tensor and tensor–Hom](../bicomplexes-total-complexes-and-tensor-products/derived-balanced-tensor-hom.md)
- [The coefficient Hochschild chain complex](the-canonical-coefficient-hochschild-bar/chain-complex.md)
- [Coefficient and algebra maps of the Hochschild complex](coefficient-and-algebra-maps-of-the-actual-hochs/map.md)
- [Mixed complexes](mixed-complexes/mixed-complex.md)
- [DG cyclic bar models](../../../../Algebra/not-yet-classified/dgcyclic-bar-models/cyclic-bar-model.md)

## Proof depends on

- [Homotopy equivalence](../../homotopy-and-derived-categories/homotopy-category-of-complexes/chain-homotopy-equivalence.md)
- [Cochain complexes](../cochain-complex.md)
- [Exact homology sequences](../homology-sequences-and-functoriality/long-exact-homology-sequence.md)

## Sources

- Jean-Louis Loday, *Cyclic Homology*, second edition, Springer, 1998, [Hochschild Homology](https://doi.org/10.1007/978-3-662-11389-9_1), [Cyclic Homology of Algebras](https://doi.org/10.1007/978-3-662-11389-9_2).
- Georg Tamme, [*Excision in algebraic K-theory revisited*](https://doi.org/10.1112/S0010437X18007236), Compositio Mathematica, 2018; [author preprint](https://arxiv.org/abs/1703.03331), on Tor-unitality and localizing invariants.
- Mariusz Wodzicki, [*Excision in cyclic homology and in rational algebraic K-theory*](https://doi.org/10.2307/1971518), Annals of Mathematics, 1989, for the nonunital bar-acyclicity branch.
- Charles A. Weibel, *An Introduction to Homological Algebra*, Cambridge University Press, 1994, [book](https://doi.org/10.1017/CBO9781139644136), “Hochschild and Cyclic Homology”.
- Markus Land and Georg Tamme, [*On the K-theory of pullbacks*](https://doi.org/10.4007/annals.2019.190.3.4), Annals of Mathematics, 2019; [open preprint](https://arxiv.org/abs/1808.05559), for localizing invariants of linear categories, including relative Hochschild homology.
