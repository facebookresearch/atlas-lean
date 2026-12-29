# Merge At Preparation

The observable continuation selected after `merge_at` has updated the
pending stack and run its trimming gallops: `finished` if it returns early
(possibly after the first gallop alone), `mergeLo` or `mergeHi` once both
gallops have completed.  Keeping the two merge continuations explicit makes
the exact state and request at the subsequent `merge_getmem` call available
to assembly proofs.
