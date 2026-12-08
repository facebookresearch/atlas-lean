# Empirical Upper Tail?

For `I > 0`, return `some (#{i | R ≤ d i} / I)` if the observed score is `some R`
and every null score is `some (d i)`. Ties count, with no pseudocount; any missing score
gives `none`.
