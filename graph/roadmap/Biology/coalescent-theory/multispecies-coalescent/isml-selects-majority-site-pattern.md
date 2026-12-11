# Cherry-pattern probabilities and the independent-sites likelihood of three-species trees

(Zhu and Yang 2021, Theorem 3). Three species evolve under the multispecies coalescent with a
molecular clock and the Jukes–Cantor model; `S` is one of the three rooted species trees.

1. If the true species tree is `S`, with any parameters `p`, the site pattern in which the two
   cherry species agree is strictly more probable than each of the two other patterns in which
   two species agree, and these two are equally probable: for `S = ((A, B), C)`,
   `p̄(xxy) > p̄(yxx) = p̄(xyx)`.
2. If the pooled count of the cherry pattern of `S` exceeds the pooled counts of the two other
   patterns in which two species agree (for `S = ((A, B), C)`,
   `x(xxy) > max (x(yxx), x(xyx))`), then at every parameter value each other species tree has
   a strictly smaller independent-sites likelihood than `S`, so every isml estimate, a
   maximizer of the likelihood over the three species trees and their parameters, has species
   tree `S`.
