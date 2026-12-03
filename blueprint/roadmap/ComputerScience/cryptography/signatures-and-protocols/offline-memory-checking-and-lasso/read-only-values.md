# Local counters suffice for read-only values

If every write returns exactly the value
reported by its read, an accepted trace can contain only initial values of the respective cells,
both in the reads and in the final snapshot. This does not certify the order of accesses.
