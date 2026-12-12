# Generalized arc consistency and its propagator

For any relation on a nonempty finite
scope, the projected domain `S` is the unique greatest GAC subdomain. It retains exactly the
supported values; a value of its domain, pinned there (that domain replaced by the singleton),
has support iff the product then has an allowed tuple. Componentwise unions preserve GAC. One
missing input domain empties all projections; GAC then holds of the input only in the totally
empty case. A wipe-out of the result detects infeasibility of this constraint alone. In a finite
network the witness is local to each incident constraint; in arity two this requires both oriented
arcs. See Bessiere et al., arXiv:0903.1139v1, §§2, 3.1, and Régin, AAAI-94, Definition 1, p. 363.

The projections use the caller's equality tests and decision procedure for `C`. For an arbitrary
predicate these can be supplied classically; the ambient value types need not be finite.
