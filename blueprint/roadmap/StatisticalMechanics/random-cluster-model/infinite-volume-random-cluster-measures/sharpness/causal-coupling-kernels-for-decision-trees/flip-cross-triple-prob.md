# Flip Cross Triple Prob

The part of `crossTripleProb μ F base left right S` carried by the base paths on which `S`
 reveals `z` in mode `flip`: as in `crossTripleProb`, but a path contributes only if it reaches a
 node revealing `z` in mode `flip`, and then contributes its weight up to that node times
 `crossTripleProb` of the subtree rooted there.
