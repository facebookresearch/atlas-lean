# Concat Assoc Left map first

`concatAssocLeftFunctor` sends `η ×ₘ (𝟙 q ×ₘ 𝟙 r)` to the image of `η` under
`concatWhiskerRightFunctor a b c q`, then under `concatWhiskerRightFunctor a c d r`,
from `(p.comp q).comp r` to `(p'.comp q).comp r`.
