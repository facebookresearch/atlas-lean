# Eager price

The larger of the winner's reserve and the Vickrey price of the filtered
bids (the highest other filtered bid, a discarded rival counting as `-1`, or `0` with no rival).
For nonnegative reserves this is the larger of the winner's reserve and the highest surviving
rival bid, and the reserve alone when no rival survives.
