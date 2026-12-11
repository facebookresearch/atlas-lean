# Flood Set

The FloodSet protocol on a finite process type with linearly ordered values (minimum-rule
variant): the state pairs the input with the seen set; each round broadcasts the seen set; the
decision is the minimum of the seen set together with the own input (on reachable states the own
input is always in the seen set, so this is the minimum seen value; carrying the input keeps
`decide` total).
