# Unannotated while commands

For a first-order language `L` and a type `Var` of program
variables: an assignment stores a variable and an `L`-term over `Var`; a conditional has an
`L`-formula over `Var` as its guard and two branches; a while loop has a formula as its guard
and a body, with no invariant; a sequence composes two commands. These are the commands obtained
from `AnnotatedCmd` by erasing annotations. There is no skip or empty sequence.
