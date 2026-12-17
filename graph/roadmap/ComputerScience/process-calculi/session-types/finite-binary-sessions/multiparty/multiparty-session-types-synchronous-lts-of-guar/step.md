# Step

Synchronous steps of recursive global types. A message or a chosen branch steps at the
head. Under a message prefix, a step of the continuation lifts. Under a choice prefix, a step
lifts when the branch list is nonempty and every branch steps by that same label. In both
cases, neither prefix participant may occur in the moving label. A recursion binder steps as
its one-step unfolding, with no label of its own.
