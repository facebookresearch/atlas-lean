# Mutation log-likelihood (Eq. (13))

For a mutation tree `T`, fitnesses `F`, `ε : ℝ`,
event times `t`, a list `L` of nodes and a state-time pair `xs`, the sum over the events `e` of
`L`, in turn, of `log (flow F (t e - s) x (T.parent e))`, where `(x, s)` is the pair reached
from `xs` by `step` at the events of `L` before `e`.

## Sources

- Skums, Tsyvina and Zelikovsky, Bioinformatics 35 (2019) i398–i407, Eq. (13).
