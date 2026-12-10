# Raw Graph Counterexample

The proposition collecting the three-gene chain example. Take one E-gene, every p-value `1/4`,
`π = 0`, `β = 3`, edge beliefs equal to the edges of `chain` (`0 → 1 → 2`) and `r = 27/16`. The
closure of `chain` is `shortcut` (`chain` with `0 → 2` added), which is its own closure and differs
from `chain`; `rawAttachmentPrior` is nonnegative, sums to one over S-genes and is not
closure-invariant; the alternative density at `1/4` is `r`; under `rawAttachmentPrior`, `chain` has
likelihood `r` and `shortcut` likelihood `r ^ 3`, with `r < r ^ 3`, and for every `lam > 2 * log r`
the log posterior of `shortcut` is below that of `chain`, `chain` is not transitively closed, and
`chain` maximizes the posterior; under the uniform attachment prior `1/3`, `chain` and `shortcut`
both have likelihood `(r + r ^ 2 + r ^ 3) / 3`, and for every `lam > 2 * log r` the log posterior of
`shortcut` is below that of `chain` and `chain` maximizes the posterior. Indices `0,1,2` represent
the three signaling genes.
