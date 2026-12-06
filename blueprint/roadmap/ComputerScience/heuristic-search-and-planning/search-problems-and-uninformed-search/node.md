# Best-first search node

A node packages an endpoint, a function extending a legal suffix
from that endpoint back to `P.initial`, and a recorded nonnegative cost. The search initializes
these with the identity and zero and extends the prefix and cost together; arbitrary values of
this type do not enforce that invariant.
