# Concat Assoc Left map middle

`concatAssocLeftFunctor` sends `𝟙 p ×ₘ (η ×ₘ 𝟙 r)` to the image of `η` under
`concatWhiskerLeftFunctor a b c p`, then under `concatWhiskerRightFunctor a c d r`,
from `(p.comp q).comp r` to `(p.comp q').comp r`.
