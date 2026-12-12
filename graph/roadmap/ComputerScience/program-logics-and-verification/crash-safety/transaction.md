# Transaction

A transaction: an identifier `id`, a list of whole-block `updates`, and a list of journal
`slots` (addresses). The structure does not constrain the slots; `Available` requires them to be
consecutive in the supplied journal order, one per begin, payload and commit record.
