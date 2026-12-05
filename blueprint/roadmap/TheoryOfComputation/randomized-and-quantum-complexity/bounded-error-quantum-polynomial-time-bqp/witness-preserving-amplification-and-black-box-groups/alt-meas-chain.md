# Branch vector of alternating measurement outcomes

For matrices `P` and `D` and a
vector `φ`, read the outcome list head-first: outcome `true` applies the current matrix and
outcome `false` its complement `1 - ·`, the current matrix being `P` for the first outcome
and alternating between `P` and `D` afterwards. The result is unnormalised. When `P` and `D`
are orthogonal projectors, it is the branch of the state `φ` on which the alternating
measurements of `{P, 1 - P}` and `{D, 1 - D}` give these outcomes.
