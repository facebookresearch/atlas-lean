# Counterexample

For `AB` and the two branches `AXXXX` and `CAB`, with unit gaps and mismatch cost three,
the explicit path deleting `C` has cost one, all completions cost at least one, and any
completion after taking the available first match on `AXXXX` costs strictly more than one.
Thus a match on one branch does not justify suppressing gaps on its sibling (§2.3).
