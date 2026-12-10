# Normalize Key

Hash a key longer than the block size `B`, then append zero bytes up to length `B` when the
resulting key is shorter than `B`; otherwise return it unchanged.
