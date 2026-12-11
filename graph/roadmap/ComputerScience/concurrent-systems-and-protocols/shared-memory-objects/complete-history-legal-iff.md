# Legality of a complete single-object sequential event history

Suppose a list of
completed operations of `H` exports to records whose positions, read invocation then response
for each record, are exactly `0, …, H.length - 1`, and every record has object `o`. Then the
records are well formed and respect real time in the given order. Their triples are legal for
the object-wise `SeqSpec` at `o` exactly when they are legal for the specification of `o`.
The position condition excludes omissions, overlaps and pending invocations.
