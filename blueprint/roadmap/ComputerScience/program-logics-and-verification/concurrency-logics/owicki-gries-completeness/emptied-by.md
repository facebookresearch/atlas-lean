# Emptied By

A statement is *emptied by deleting the assignments to `A`* when no original command of it
survives the deletion: an assignment is emptied exactly when its target lies in `A`, a sequence
exactly when both of its sides are emptied, and `skip`, conditionals, loops, `await` and
parallel composition are never emptied (`skip` survives, and the others are rebuilt). Only such
deletion-caused emptiness lets a sequential composition drop a side; original `skip` operands
are kept.
