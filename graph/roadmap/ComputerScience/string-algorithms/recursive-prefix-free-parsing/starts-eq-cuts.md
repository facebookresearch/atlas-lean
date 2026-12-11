# Starts eq cuts

For every text and window width, accumulating the lengths of its actual phrase occurrences
minus `w` yields exactly all accepted window starts in `⊥^w T ⊥^w`, in order, including both
endpoints. The word rule always includes the all-bottom window. Consecutive starts, even ones
less than `w` apart, therefore delimit the phrases with a `w`-letter overlap.
