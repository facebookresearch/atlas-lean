# Project step sound

Projection soundness for global steps, up to regular-tree equality. A step of a
well-formed type has distinct sender and receiver, and every role has projections `T` before
and `T'` after the step such that: the sender's `T` steps by the sender's action, and the
receiver's `T` by the receiver's action, to a type tree-equal to `T'`; for every other role,
`T` and `T'` are tree-equal. `RecGlobalType.Projects.step_sound` gives the same for every
closed, guarded, label-valid projection `T`, such as the computed one.
