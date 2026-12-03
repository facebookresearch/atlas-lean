# Local Explore

Explore the pairs of leaves reachable from a worklist by matching local nodes. Only
previously unseen pairs are checked, each once; pairs in the initial `seen` list are trusted
and skipped. Returns `false` on a mismatch of an unseen pair or when `fuel` runs out first.
Callers that perform a full check start with an empty `seen` list.
