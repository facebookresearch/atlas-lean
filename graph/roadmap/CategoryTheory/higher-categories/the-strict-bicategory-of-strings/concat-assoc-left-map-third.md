# Concat Assoc Left map third

`concatAssocLeftFunctor` sends `𝟙 p ×ₘ (𝟙 q ×ₘ η)` to the image of `η` under
`concatWhiskerLeftFunctor a c d (p.comp q)`, from `(p.comp q).comp r` to
`(p.comp q).comp r'`. The proof uses `concatFunctor a b c` applied to the product
identity and its `map_id` equation before the outer map.
