# Contig Depth

The read depth of a base of a contig that collapses `k` copies of its sequence: the base lies at
genome position `p c` in copy `c`, every read covering any of these positions maps to the contig,
and the depths (`depth`) of the `k` positions add up (a read covering several of them counts once
for each).
