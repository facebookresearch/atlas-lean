# Physical access in a link-cut forest

For weights in a monoid, splay the current handle, save its up-pointer and switch its right
child to the suffix exposed so far. In a represented forest the saved pointer leads to the next
segment; when it is absent, splay the original target in the joined path. Each switch costs a
work block even if no rotation was needed. Exhausted loop fuel gives failure.
