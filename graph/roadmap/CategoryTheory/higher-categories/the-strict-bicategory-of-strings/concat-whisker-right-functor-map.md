# Concat Whisker Right Functor map

For fixed `q`, the image of `η : p ⟶ p'` is the induced cell from
`p.comp q` to `p'.comp q` represented by `(pathEvalConcatIso p q).hom`, followed by
`η.hom ▷ pathEval q`, followed by `(pathEvalConcatIso p' q).inv`. Both endpoint
comparison isomorphisms are the specified concatenation evaluations.
