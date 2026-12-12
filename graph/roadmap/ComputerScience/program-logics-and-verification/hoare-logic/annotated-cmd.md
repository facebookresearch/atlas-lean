# Properly annotated while commands

For a first-order language `L` and a type `Var` of
program variables, an assignment stores a variable and an `L`-term over `Var`. A conditional has
an `L`-formula over `Var` as its guard and two properly annotated branches. A while loop has a
formula as its guard, a formula as its invariant and a properly annotated body. A sequence starts
with a command and appends either an assignment without an assertion, or a nonassignment
preceded by an assertion (also an `L`-formula over `Var`). There is no empty sequence or skip.
The index is `true` only for a single assignment, and `false` for a conditional, loop or sequence.
See Mike Gordon, *Background reading on Hoare Logic*, §3.3 and the sequence cases of §3.4.
