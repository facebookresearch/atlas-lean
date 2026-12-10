# Split Arcs

Scan tagged arc records once. Each iteration charges a read and a marking-bit test,
then one redirected-record write and, for unmarked arcs, one avoiding-record write.
Both output records retain the original label, tail, and capacity.
