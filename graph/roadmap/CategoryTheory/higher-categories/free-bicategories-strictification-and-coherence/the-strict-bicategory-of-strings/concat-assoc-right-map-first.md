# Concat Assoc Right map first

`concatAssocRightFunctor` sends `η ×ₘ (𝟙 q ×ₘ 𝟙 r)` to the image of `η` under
`concatWhiskerRightFunctor a b d (q.comp r)`, from `p.comp (q.comp r)` to
`p'.comp (q.comp r)`. The proof uses `concatFunctor b c d` applied to the product
identity and its `map_id` equation before the outer map.
