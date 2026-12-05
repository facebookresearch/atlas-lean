# Relative adjunctions are preserved by base change

A right adjunction F⊣G relative to E restricts along every functor E′→E to a right adjunction between the categorical pullbacks C×_E E′ and D×_E E′, relative to E′. In particular G_e is right adjoint to F_e on every fibre. Categorical-fibration presentations compute these pullbacks by ordinary simplicial pullbacks.

## Proof sketch

Rectify the counit over E. Right mapping spaces in a strict pullback are pullbacks of the right mapping-space models; their map to the base mapping space is a Kan fibration. The natural adjunction equivalence therefore remains an equivalence after the homotopy pullback over $Map_{E′}(e′_0,e′_1)$. Its pulled-back counit has identity base image and is an adjunction counit. Return to the intrinsic categorical pullbacks using the specified equivalence of the rectified adjunction. An object of the categorical pullback carries a base gluing equivalence; the categorical-fibration equivalence-lifting property converts it to a strict pullback object. The same right-mapping pullbacks give full faithfulness, verifying the asserted strict presentation.

## Depends on

- [Right adjoint relative to a base infinity-category](relative-right-adjoint.md)
- [Categorical fibrations are inner fibrations with equivalence lifting](../../../../../Topology/simplicial-homotopy-theory/kan-quasi-category-foundations/quasi-category-foundations/model-structures-and-fibrations/categorical-fibration-criterion.md)

## Proof depends on

- [A relative counit can be chosen strictly over the base](relative-counit-rectification.md)
- [Inner fibrations induce Kan fibrations on right mapping spaces](../../../../../Topology/simplicial-homotopy-theory/kan-quasi-category-foundations/quasi-category-foundations/mapping-spaces-and-cores/right-mapping-space-inner-fibration.md)

## Sources

- Tom Bachmann and Marc Hoyois, Norms in motivic homotopy theory, Astérisque 425 (2021), DOI 10.24033/ast.1147; locators in the [author copy dated 28 May 2020](https://hoyois.app.uni-regensburg.de/papers/norms.pdf), Appendix D, p. 114, paragraph immediately before Lemma D.3: relative right adjoints are fibrewise, with the cited base-change criterion.
- Jacob Lurie, [*Higher Algebra*, author edition of 18 September 2017](https://www.math.ias.edu/~lurie/papers/HA.pdf), Remark 7.3.2.4 and Proposition 7.3.2.5, pp. 1290–1291: base change along any functor for categorical-fibration presentations, including restriction to each fibre.
