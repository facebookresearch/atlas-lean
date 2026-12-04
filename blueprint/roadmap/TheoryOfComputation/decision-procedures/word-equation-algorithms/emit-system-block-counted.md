# Emit System Block Counted

Instrument the block writer in a token-record model. Count one step per
record visit, one per symbol copied by its two appends, and one at the empty
record list. An existing tail is shared rather than copied. The counter is an
annotation; arithmetic used to maintain it is not part of this cost model.
