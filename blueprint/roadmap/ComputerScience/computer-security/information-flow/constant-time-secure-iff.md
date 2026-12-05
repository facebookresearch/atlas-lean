# Constant-time security via pointwise array agreement

For the supplied transition system,
program entries, complete endpoints, optional array stores and branch-observing leakage, low
equivalence can be checked cellwise at every natural index of every public variable. Compare the
optional cell values: `some` at an ordinary store and `none` at an error store. For complete
finite runs of `p`, including failures ending in `skip` in the while semantics, agreement on `Xᵢ`
at entry and `Xₒ` at the endpoint implies equality of the concatenated observations through that
endpoint, including for zero-step runs. For infinite runs of `p`, agreement on `Xᵢ` at entry
implies equality of the observation lists at every position.
