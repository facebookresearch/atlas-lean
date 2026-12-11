# Randomized Mark Step

Serve a request `p` from marking state `s`, returning a joint PMF on the cache event and
successor marking state. On a miss with a full cache of positive capacity, each pair consisting
of event `.miss p (some v)` and a successor with cache list `p :: s.cache.1.erase v` and marks
`insert p (phaseMarks s.cache.1 s.marked)`, for some `v ∈ eligibleVictims s`, has mass the inverse
of `(eligibleVictims s).card`. Eligible victims are cached pages unmarked after the phase check,
which clears all marks if all cached pages were marked. Every other pair has mass zero on that
branch. A hit keeps the cache and marks `p`; a miss with room loads and marks `p` without eviction;
a zero-capacity miss leaves the state unchanged.
