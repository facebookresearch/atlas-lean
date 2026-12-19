# Concat Evaluation Iso naturality

The comparison `pathEvalConcatIso` is natural in both two-cells: for `η : p ⟶ p'` and
`θ : q ⟶ q'`, the evaluation of `(concatFunctor a b c).map (η ×ₘ θ)` followed by
`(pathEvalConcatIso p' q').hom` equals
`(pathEvalConcatIso p q).hom ≫ (η.hom ▷ pathEval q ≫ pathEval p' ◁ θ.hom)`.
