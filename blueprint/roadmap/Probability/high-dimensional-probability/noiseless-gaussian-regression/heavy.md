# Heavy

A strict descendant is heavy if `(conditionalLaw R.carrier).toReal` strictly exceeds
the cutoff. For example, pass `ProbabilityTheory.cond P E` for a current conditioning event
`E`; the predicate does not use the unconditional mass under `P`. For an arbitrary supplied
measure, `ENNReal.toReal` sends infinite mass to zero.
