# Sortslice Reverse Traced empty one past regression

The totalized empty range is also safe at the one-past endpoint admitted
by `RangeInBounds`; no attempted dereference is fabricated.
