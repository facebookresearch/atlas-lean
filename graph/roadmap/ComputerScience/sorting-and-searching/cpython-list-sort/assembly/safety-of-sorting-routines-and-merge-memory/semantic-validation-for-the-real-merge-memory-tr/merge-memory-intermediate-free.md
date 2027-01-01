# Merge Memory Intermediate Free

The intermediate snapshot just after `merge_freemem` (released for heap
storage, unchanged for inline storage) which the C control flow exposes when
`merge_getmem` leaves the signed-capacity reuse branch.  This is a raw
observation constructor: the semantic lemmas below prove that its `some`
case is exactly the state immediately after `mergeFreemem`.
