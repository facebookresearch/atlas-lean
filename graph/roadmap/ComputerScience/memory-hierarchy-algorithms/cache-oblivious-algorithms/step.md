# Step

For one legal operation, return the accessed offset and the next queue state. If
`used < slots`, an enqueue writes offset `(head + used) % slots` and raises `used` by one. If
`0 < used`, a dequeue reads offset `head`, moves `head` to `(head + 1) % slots` and lowers `used`
by one. Otherwise (overflow or underflow) the result is `none`. Since the tail wraps modulo the
capacity, inserting at the last word can be followed by inserting at the first word.
