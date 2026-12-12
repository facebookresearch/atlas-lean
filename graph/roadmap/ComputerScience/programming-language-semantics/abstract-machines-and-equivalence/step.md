# Step

One step of the grouped Krivine machine.

* An application continues with its function in the same environment and pushes the
  unevaluated argument together with the current environment onto the stack.
* An abstraction block of arity `n` with at least `n` stack entries continues with its body.
  The first `n` closures, in stack order, form a new frame with the old environment as
  parent. The remaining stack suffix is unchanged.
* A variable follows its depth's parent links and selects its slot. On a successful lookup,
  the machine continues with the selected closure's term and captured environment, leaving
  the stack unchanged.

Constants (including the dummy), abstraction blocks with too few arguments, and failed
variable lookups have no transition.
