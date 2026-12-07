# Paired Aligned Mixed Level Step

One step of the recursive paired construction: a scale at least `previousScale` at which the
primal and dual boundary-band scores exceed `1 - scoreEpsilon`, a paired schedule, a normal and
a rotated paired mixed boundary score, and a connector radius at least `previousConnector` at
which the four primal and dual pair-merge errors between opposite corner sources are below
`mergeEpsilon`.
