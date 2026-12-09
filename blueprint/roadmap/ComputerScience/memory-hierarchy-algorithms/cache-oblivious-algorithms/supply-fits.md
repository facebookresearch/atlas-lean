# Supply fits

If a buffer holds at most `2 * q` records and one call of the left child emits at most `q`
records, then after `supply q` the buffer still holds at most `2 * q` records.
