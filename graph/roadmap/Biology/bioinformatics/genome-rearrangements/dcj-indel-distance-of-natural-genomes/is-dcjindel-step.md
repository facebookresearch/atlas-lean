# Is DCJIndel Step

One operation of the DCJ-indel model turns the genome `s.2` on the markers `s.1` into the
genome `s'.2` on the markers `s'.1`, when `UA` and `UB` are the markers that only the first and
only the second of the two genomes being compared have: a double cut and join (`IsDCJ`); the
deletion of a contiguous segment of markers of `UA` (`deleteSegment`); or the insertion of a
contiguous segment of markers of `UB`, whose deletion from `s'.2` gives back `s.2`. The result
is a genome on `s'.1`.
