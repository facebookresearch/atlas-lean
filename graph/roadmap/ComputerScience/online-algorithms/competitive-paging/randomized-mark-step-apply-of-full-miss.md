# Randomized Mark Step apply of full miss

For a request `p` that misses a full cache of positive capacity in state `s`, the joint mass
of an event and successor state is the inverse of `(eligibleVictims s).card` if there is a victim
`v ∈ eligibleVictims s` such that the event is `.miss p (some v)`, the successor cache list is
`p :: s.cache.1.erase v`, and the successor marks are `insert p (phaseMarks s.cache.1 s.marked)`.
Eligible victims are the cached pages left unmarked after the phase check, which clears all marks
if all cached pages were marked. Every other pair has mass zero.
