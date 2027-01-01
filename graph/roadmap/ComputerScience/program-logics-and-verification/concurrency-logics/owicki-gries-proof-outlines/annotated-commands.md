# Annotated commands

Over a state type `State`, `basic r f` records the assertion `r`
and a deterministic state update `f`. Sequences compose two annotated commands. A conditional
has assertion `r`, guard `b`, and two branches; a while loop has assertion `r`, guard `b`,
invariant `inv`, and an annotated body. `await r b body` has assertion `r`, guard `b`, and a
sequential, unannotated body from the parameter type `Body`. Assertions and guards are sets of
states. See Prensa Nieto, *Hoare Logic for Parallel Programs*, §1.1, `OG_Com.ann_com`.
