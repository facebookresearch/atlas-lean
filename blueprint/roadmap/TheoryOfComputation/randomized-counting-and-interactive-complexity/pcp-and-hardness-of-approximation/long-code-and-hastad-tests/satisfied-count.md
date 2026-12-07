# Clauses satisfied by a list assignment

For a CNF formula `φ` and a
bitstring `a`, read `a` as the assignment giving variable `v` the value `a[v]`
if `v < |a|` and false otherwise. The satisfied count is the number of clauses
of `φ`, counted with multiplicity, that contain a literal `(v, b)` whose
variable gets the value `b`.
