# Mul B

Shift-and-add multiplication: for each bit of `a`, from the most significant down, double
the partial product and add `b` when the bit is set. One tick per bit of `a` for the test,
plus the cost of the additions.
