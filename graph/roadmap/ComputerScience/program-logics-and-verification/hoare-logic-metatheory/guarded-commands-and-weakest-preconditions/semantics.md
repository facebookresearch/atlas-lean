# Semantics

Operational semantics of guarded commands: a selection relation `select arms state arm` that
holds exactly when `arm` is one of `arms` with a true guard in `state` (so it depends only on which
arms occur), and a step relation on configurations in which a finished run moves to `done`, a basic
statement steps by `execBasic`, an alternative aborts when every guard is false and otherwise runs
a selected body, a repetition exits when every guard is false and otherwise runs a selected body
and then repeats, `done` and `abort` have no steps, and a repetition that terminates properly ends
in a state where every guard is false.
