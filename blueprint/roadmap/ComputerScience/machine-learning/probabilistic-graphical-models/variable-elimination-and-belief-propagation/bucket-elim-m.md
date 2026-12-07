# Timed bucket elimination

Bucket elimination with a counted cost: for each variable, from
the highest rank to the lowest, it charges the cost of the elimination step and eliminates the
variable; then it charges one unit fewer than the number of factors left and returns the product of
their values at the assignment $x$. The charge is the tabulated-message cost of the cost model;
the fold itself appends message functions rather than materializing their tables.
