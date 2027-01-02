# Assertions in an annotated command

Collect the annotations `r` and the loop invariants
from the command and its annotated subcommands. This includes both branches of a conditional
and the loop body. Guards and the unannotated `await` body do not contribute assertions.
See Prensa Nieto, *Hoare Logic for Parallel Programs*, §1.4, `OG_Hoare.assertions`.
