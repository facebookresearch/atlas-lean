# Prefix Free PRFSecure

Prefix-free PRF security relative to the supplied class `Efficient` of distinguisher
families: every efficient family whose executions are prefix-free has negligible
`prfAdvantage`. The existing experiments sample an independent uniform key and coins in the
real world, and an independent uniform function on the entire bounded domain and coins in the
random world. `Efficient` must encode the intended polynomial-time restriction; a polynomial
query bound alone does not suffice. As with `PRFSecure`, evaluation efficiency of `F` is not
imposed by this relative security predicate.
