# Query

Query `key`: scan its probe sequence in circular order from `hash key`, skipping
tombstones and slots holding other keys. Return the matching slot's index on a hit, and `none`
at the first free slot or after scanning all `n` slots.
