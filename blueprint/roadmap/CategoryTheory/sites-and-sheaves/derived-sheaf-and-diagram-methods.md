# Derived sheaf and diagram methods

Functor categories and sheaves of modules admit resolution and derived comparison methods
under their categorical existence hypotheses. Derived sections, tensor and Hom interact
with sheafification, change of site and change of coefficients.

Čech and hypercover constructions compute derived objects under the required acyclicity
or descent conditions. Pointwise calculations and global derived calculations are
separate, and finite exactness does not imply preservation of arbitrary products or limits.
The diagram-category and sheaf branches retain their own model and descent hypotheses.

## Expansion

Keep ordinary sheaf operations, derived sections and total-model comparison separate.

1. Construct the coefficient, sheafification, diagram and ordinary restriction functors
   under their own categorical and universe hypotheses. Identify their actual maps on
   Hom, Ext and connecting classes and prove identity, composition and coefficient
   naturality. The full abelian-sheaf setting and a quasi-coherent subcategory are distinct
   applications, with no silent coefficient-universe identification.
2. Compute derived sections through an actual injective or K-injective model and its
   augmentation. A representability comparison in degree zero is a starting point for the
   derived computation, not an assumed cohomology isomorphism in every degree.
3. Establish commutation with the particular products, kernels, quotients or homology maps
   used by the total model. Global sections preserves the limits supplied by its right
   adjoint structure; quotient or homology commutation requires the separate exactness or
   acyclicity conditions of the model. Do not infer the needed equations from faithfulness
   or monicity of an unrelated map.
4. Compare the actual derived-section and total-resolution maps, retaining the coefficient
   functor, unit, counit, truncation and column-boundary equations. State the descent,
   model-preservation and convergence hypotheses of the comparison. An ordinary Ext
   restriction map does not establish agreement with a completed or unbounded total.

## Completion criteria

Each ordinary operation has its actual coefficient and site maps and their naturality
laws. Each derived computation binds the selected resolution and its unit or augmentation;
its total comparison proves the actual maps and boundary equations under its own support
and obstruction hypotheses. Concrete nonsplit and nonidentity coefficient cases are
computed from raw classes before the model comparison. The diagram, ordinary-sheaf,
bounded-derived and unbounded-total branches are not counted as interchangeable results.

## Depends on

- [The derived category](../homological-algebra/homotopy-and-derived-categories/derived-category.md)
- [Grothendieck topologies](grothendieck-topology.md)
- [Cochain complexes](../../HomologicalAlgebra/complexes-and-homology/cochain-complex.md)
- [Unbounded resolution methods](../homological-algebra/homotopy-and-derived-categories/unbounded-resolution-methods.md)
- [Coherent derived comparisons](../homological-algebra/homotopy-and-derived-categories/coherent-derived-comparisons.md)

## Proof depends on

- [The Čech complex of a presheaf](cech-complex-of-a-presheaf.md)

## Sources

- Charles A. Weibel, *An Introduction to Homological Algebra*, Cambridge University Press, 1994, [book](https://doi.org/10.1017/CBO9781139644136), “Derived Functors,” “Spectral Sequences,” “Simplicial Methods in Homological Algebra,” and “The Derived Category”.
- Sergei I. Gelfand and Yuri I. Manin, *Methods of Homological Algebra*, second edition, Springer, 2003, [Derived Categories and Derived Functors](https://doi.org/10.1007/978-3-662-12492-5_3).
- Nicolas Spaltenstein, [*Resolutions of unbounded complexes*](https://www.numdam.org/item/CM_1988__65_2_121_0/), Compositio Mathematica, 1988.
- The Stacks Project, *Cohomology on Sites*, “Čech cohomology and cohomology” ([Tag 03AV](https://stacks.math.columbia.edu/tag/03AV)), and *Hypercoverings*, “Acyclicity” ([Tag 01GA](https://stacks.math.columbia.edu/tag/01GA)) and “Čech cohomology and hypercoverings” ([Tag 01GU](https://stacks.math.columbia.edu/tag/01GU)), at revision `a04446e57ec1fbc252a871afcec7752fb2807b14`, for the Čech and hypercover comparisons under their stated conditions.
