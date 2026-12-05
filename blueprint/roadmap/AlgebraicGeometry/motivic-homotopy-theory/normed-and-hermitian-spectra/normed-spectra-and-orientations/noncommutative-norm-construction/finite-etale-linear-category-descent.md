# Finite étale descent for finite-presentation linear categories

The presheaves of symmetric monoidal (infinity,2)-categories R↦Cat_R^ft and R↦Cat_R^fp are sheaves for the finite étale topology. Here Cat_R^ft consists of compactly generated presentable stable R-linear categories with a compact generator, and Cat_R^fp of compact objects of Cat_R^cg. In particular, faithfully flat finite étale base change reflects both conditions.

## Proof sketch

Trace makes finite étale restriction and extension ambidextrous. Apply quasi-coherent module descent to the Čech nerve, and use compactness of Mod_R to retract it from a finite stage. This reflects the compact-generator and compact-object properties. Descent for all presentable linear categories and their left-adjoint functor categories, followed by compact-generation descent, gives the (infinity,2)-categorical sheaf statements.

## Depends on

- [Linear stable categories of finite presentation](../finite-presentation-linear-stable-category.md)
- [Symmetric monoidal infinity-category](../../../../../CategoryTheory/monoidal-categories/higher-algebra/derived-morita-theory/monoidal-categories-and-algebras/symmetric-monoidal-infinity-category.md)

## Proof depends on

- [Frobenius algebras give equivalent free and cofree modules](../../../../../CategoryTheory/monoidal-categories/higher-algebra/derived-morita-theory/finite-etale-linear-descent/frobenius-forgetful-ambidexterity.md)

## Expansion

- Expand the finite étale trace/Frobenius module identification, quasi-coherent Čech descent, the finite-stage compact retraction, and the derived fppf/étale descent of linear categories and compact-preserving functors. These are actual original proof inputs of 15.5–15.6. The finite étale scope must not be silently upgraded to arbitrary étale descent for Cat_R^fp (Remark 15.7).

## Sources

- Tom Bachmann and Marc Hoyois, Norms in motivic homotopy theory, Astérisque 425 (2021), DOI 10.24033/ast.1147; locators in the [author copy dated 28 May 2020](https://hoyois.app.uni-regensburg.de/papers/norms.pdf), Lemmas 15.5 and 15.6, pp. 84–85, including finite Čech-stage retraction and functor-category descent.
