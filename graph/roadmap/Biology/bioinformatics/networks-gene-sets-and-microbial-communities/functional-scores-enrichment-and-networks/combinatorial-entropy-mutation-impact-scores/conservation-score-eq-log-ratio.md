# Count-ratio formula for the conservation score

For a column of `N` proteins whose
21 symbol counts sum to `N`, replacing one occurrence of a present symbol `wt` by a distinct
symbol `mt` gives `ln (counts wt / (counts mt + 1))`, using real division and natural log.
Both sides of the ratio are positive, including when `counts mt = 0`.
This is equation (3) of Reva, Antipin and Sander (2011), with the log ratio inverted and its
leading minus sign removed.
