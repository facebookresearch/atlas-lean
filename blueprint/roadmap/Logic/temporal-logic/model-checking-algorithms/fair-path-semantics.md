# Fair Path Semantics

Path semantics and finite LTL fairness assumptions for a labelled transition system.

For a transition system `lts` with initial states `initial` and state labelling `labelling`,
this packages the run predicates `paths` (all infinite runs of `lts`) and `initialPaths` (the
runs in `paths` whose first state lies in `initial`); the valuation `valuation` making an
atom true at a state exactly when it belongs to that state's label set; LTL truth `holds` of
a formula on a run under that valuation; the translation `constraintFormula` of each fairness
constraint to an LTL formula (`G F C` unconditionally, `G F B → G F C` for strong constraints,
`F G B → G F C` for weak ones); finite fairness assumptions `assumptionFormula` as the
conjunction of the translations of a list of constraints (the empty assumption is truth); the
fair paths `fairPaths` (all infinite runs satisfying the assumption, read from the first
state); and satisfaction `satisfiesFair` under an assumption (every fair initial path
satisfies the formula).

Fair paths range over all infinite runs meeting the assumption, while system satisfaction
quantifies only over the fair initial paths.
