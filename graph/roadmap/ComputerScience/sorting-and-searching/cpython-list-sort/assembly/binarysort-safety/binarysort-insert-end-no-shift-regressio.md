# Binarysort insert end no shift regression

A rightmost insertion has a zero-length shift but still performs the
source's key-pivot write, value-pivot read, and value-pivot write in order.
