# One sweep step

Examining a cell `c` clears its mark if `c` is marked, and otherwise
reclaims `c` by adding it to the front of the free list.
