# Defining equations of auxiliary-assignment deletion `S_A`

Assignments to variables
of `A` disappear; `skip`, every guard and every other assignment are kept verbatim; deletion
recurses into both branches of conditionals, loop bodies, `await` bodies and both
components of parallel composition. A sequence drops each side that `EmptiedBy` marks as
emptied, that is, a side none of whose original commands survives, and returns the deletion of
the other side; it is replaced by a new `skip` only when both sides are emptied. A surviving
side whose deletion happens to be `skip` (an original `skip`) is kept.
