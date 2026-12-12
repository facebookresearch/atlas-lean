# Concat Whisker Left Functor map

For fixed `p`, the image of `η : q ⟶ q'` is the induced cell from
`p.comp q` to `p.comp q'` represented by `(pathEvalConcatIso p q).hom`, followed by
`pathEval p ◁ η.hom`, followed by `(pathEvalConcatIso p q').inv`. Both endpoint
comparison isomorphisms are the specified concatenation evaluations.
