# Specification of the reference retroactive-history machine, as a statement

The reference machine `run` implements retroactive
operations on a legal finite history of updates at distinct timestamps. The ordered list
`history.toList` is replayed from `initial`; `step` returns `none` for an illegal update.
Insertion requires a vacant timestamp, deletion requires an occupied timestamp, and either
edit succeeds exactly when the entire edited history remains legal. Replaying the edited
history includes every later update, so its effects propagate along the single timeline.
Both interfaces answer present queries on the resulting present state. The full interface
also answers queries after the updates at or before the specified time; `Request.queryAt`
is available only with `full = true`. Ordinary present updates are insertions at a new time
after all recorded updates. No complexity bound is asserted.

## Sources

- E. D. Demaine, J. Iacono and S. Langerman, "Retroactive data structures", ACM Transactions on Algorithms 3(2), Article 13 (2007), §§2.1–2.4; https://doi.org/10.1145/1240233.1240236. Sections 2.1–2.4 define the partial and full interfaces and assume valid edits. The paper does not prove the replay and rejection specification for `run`.
