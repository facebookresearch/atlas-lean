# Spec Step

A speculative transition of a μASM program under a prediction oracle.

* On an enabled stack a non-branch takes its ordinary step, including silent termination at
  a missing label. It keeps the same observations, counter and history and decrements every
  length, except that a barrier sets them all to zero.
* On an enabled stack a conditional branch sets the program counter to the oracle's prediction,
  decrements all older lengths and pushes the snapshot with the old counter as identifier,
  the returned length and the prediction. It increments the counter, records the prediction
  in the history and emits a start followed by the predicted target.
* A zero-length transaction with enabled younger suffix resolves using the ordinary successor
  of its snapshot. Both outcomes record the actual destination in the history and preserve the
  counter. A correct prediction emits a commit and removes only that transaction without changing
  the live configuration. Otherwise a rollback followed by the actual target is emitted; the
  successor replaces the live configuration and the transaction and its suffix are discarded.

## Sources

- ATLAS roadmap, *Speculative semantics with prediction oracles*, citing [Guarnieri et al., *SPECTECTOR* (§IV, Figure 6)](<https://www.microsoft.com/en-us/research/wp-content/uploads/2019/07/spectector.pdf>) (not read; unverified).
