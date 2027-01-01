# Agrees With Slice

A direct source and a reviewed `SortSlice` call give the same optional
read at every logical index of the searched half-open range `[0, n)`: the
same entry (key and payload), or `none` from both.  So the range need not be
valid: that is the separate condition `ValidRange`.  The two bases are
intentionally independent: a temporary source can retain its real physical
offset while the materialized transcription slice starts at zero.
