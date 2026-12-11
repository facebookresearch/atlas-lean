# Charged solver states

A solver state together with the accumulated charge in the indexed
unit-cost model. Solution and successor lists enumerate sets whose membership tables support
constant-time lookup and insertion; pending lists and the work-list support constant-time cons and
removal. The charge models these operations, rather than Lean's list-membership implementation.
