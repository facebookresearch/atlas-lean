# Relative right adjoints for locally cocartesian fibrations

Let p:C→E and q:D→E be categorical fibrations of quasi-categories which are locally cocartesian: each pullback to an edge Δ[1]→E is a cocartesian fibration over Δ[1]. Let F:C→D be over E. Then F has a right adjoint G relative to E exactly when each fibre F_e:C_e→D_e has a right adjoint and F preserves locally cocartesian edges. In this case G restricts on D_e to the specified right adjoint of F_e, up to its canonical equivalence. Equivalently the theorem applies to locally cocartesian maps of infinity-categories, using categorical pullbacks for their fibres.

## Proof sketch

For sufficiency, choose the right adjoint of F_e and its counit ε_y:F_e(G_e y)→y in each fibre. For x∈C_a and α:a→e, choose a locally cocartesian lift x→α_!x. Its mapping-fibre comparison, and the preserved lift under F, identify composition with ε_y on the homotopy fibre over α with the fibre adjunction equivalence. Therefore Map_C(x,G_e y)→Map_D(Fx,y) is an equivalence on every homotopy fibre over Map_E(a,e), hence an equivalence. Representability assembles these universal arrows into a coherent right adjoint G. Its counit has equivalence base components, so pointwise detection makes qε an equivalence and gives the relative adjunction. Conversely rectify a relative counit strictly over E and base-change it to each vertex and each edge. The fibre restrictions are adjunctions. For a locally cocartesian x→x′, test its image under F against objects of the target fibre: the relative adjunction and the original local mapping-fibre formula give the required local cocartesian mapping criterion in D. Thus F preserves local lifts. Base change identifies each restriction of G with the specified fibre right adjoint, up to the unique adjoint equivalence.

## Depends on

- [Right adjoint relative to a base infinity-category](relative-right-adjoint.md)
- [Cocartesian Fibration](../../../../../Topology/not-yet-classified/categorical-cocartesian-sections/cocartesian-fibration.md)
- [Locally cocartesian fibration](../fibrations-and-straightening/locally-cocartesian-fibration.md)
- [Categorical fibrations are inner fibrations with equivalence lifting](../../../../../Topology/simplicial-homotopy-theory/kan-quasi-category-foundations/quasi-category-foundations/model-structures-and-fibrations/categorical-fibration-criterion.md)

## Proof depends on

- [Mapping-space fibres detect locally cocartesian edges](../fibrations-and-straightening/locally-cocartesian-mapping-fiber.md)
- [A relative counit can be chosen strictly over the base](relative-counit-rectification.md)
- [Relative adjunctions are preserved by base change](relative-adjunction-base-change.md)
- [Representability criterion for higher adjoints](../../yoneda-and-presheaves/representability-criterion-for-adjoints.md)
- [Natural equivalences are detected pointwise](../../../../../Topology/simplicial-homotopy-theory/kan-quasi-category-foundations/quasi-category-foundations/quasi-categories-and-functors/pointwise-functor-equivalence.md)

## Sources

- Tom Bachmann and Marc Hoyois, Norms in motivic homotopy theory, Astérisque 425 (2021), DOI 10.24033/ast.1147; locators in the [author copy dated 28 May 2020](https://hoyois.app.uni-regensburg.de/papers/norms.pdf), Lemma D.3(1), pp. 114–115, citing the dual of Higher Algebra Proposition 7.3.2.6. The intrinsic fibres are categorical pullbacks; the checked simplicial presentation uses locally cocartesian categorical fibrations.
- Jacob Lurie, Higher Topos Theory, Annals of Mathematics Studies 170, Princeton University Press (2009), corrected author edition of 2 August 2012 — [source edition](https://www.math.ias.edu/~lurie/papers/HTT2012.pdf), Corollary 2.4.6.5; Propositions2.4.4.2–2.4.4.3 and5.2.4.2; Proposition 3.1.2.1(2) for pointwise natural equivalences. Actual coherent mapping-fibre and representability proof inputs.
