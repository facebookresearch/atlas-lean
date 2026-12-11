# Force Collapse rotation cost regression

Kernel-checked regression for the reviewed adaptive-minrun counterexample
to literal final-tree equality.  The scan has already paid 213 and leaves
open-subtree lengths `[148, 36, 32, 32, 8]`.  Paper top-pair completion totals
476, whereas CPython's strict third-last branch lowers it to 472, giving
complete costs 689 and 685.
