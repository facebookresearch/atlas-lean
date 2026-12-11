# Concat Assoc Right map third

`concatAssocRightFunctor` sends `𝟙 p ×ₘ (𝟙 q ×ₘ η)` to the image of `η` under
`concatWhiskerLeftFunctor b c d q`, then under `concatWhiskerLeftFunctor a b d p`,
from `p.comp (q.comp r)` to `p.comp (q.comp r')`.
