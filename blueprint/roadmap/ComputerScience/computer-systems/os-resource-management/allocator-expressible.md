# Allocator Expressible

The allocator is expressible in input form: some nonempty sequence with
a non-trap input cell and a relocation-bounds encoding installs, for every
target `r` and every supervisor-mode state, `r` from the encoded input while
staying in supervisor mode, leaving storage (in particular the trap vector)
intact. A NOP allocator choosing a prestate fails.
