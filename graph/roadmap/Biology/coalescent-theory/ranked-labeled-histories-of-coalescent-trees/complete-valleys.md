# Complete Valleys

The extended noise has a peak on either side of each valley. Its valleys, in order,
are precisely the `n` noise values. Split at the deepest valley, recursively. Every external
slot represents a peak, giving `n + 1` leaves; the heights of those peaks do not matter.
