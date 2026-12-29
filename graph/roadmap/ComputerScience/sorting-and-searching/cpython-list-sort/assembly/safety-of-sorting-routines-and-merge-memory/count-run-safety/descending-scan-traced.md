# Descending Scan Traced?

Traced descending scan.  It probes `next < previous` first, then
`previous < next`, and delegates each equality block that is followed by a
strictly smaller key to `reverseLastEqualTraced?`; a trailing block is left
unreversed and reported in `equalTail`.
