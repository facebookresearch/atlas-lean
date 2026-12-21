# Concat Assoc Right map middle

`concatAssocRightFunctor` sends `𝟙 p ×ₘ (η ×ₘ 𝟙 r)` to the image of `η` under
`concatWhiskerRightFunctor b c d r`, then under `concatWhiskerLeftFunctor a b d p`,
from `p.comp (q.comp r)` to `p.comp (q'.comp r)`.
