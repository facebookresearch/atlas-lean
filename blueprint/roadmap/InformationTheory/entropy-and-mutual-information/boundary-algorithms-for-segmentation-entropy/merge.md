# Merge

Compare the two heads and emit the smaller, consuming both on a tie. Stop as soon as one
input is empty; an arbitrary other input can have unconsumed endpoints. For segmentations of the
same positive length `n`, both increasing lists end at `n`, so nothing is discarded. At `n = 0`
both input lists are empty. The cost pair counts head comparisons and cursor advances.
