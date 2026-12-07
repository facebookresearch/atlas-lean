# Return Expressible

The return is expressible in input form: some nonempty sequence with
a non-trap input cell installs, for every target `p` and every supervisor-mode
state, `p` from the encoded input, leaving storage (in particular the trap
vector) intact. A supervisor-locked machine fails.
Proper prefixes of the sequence stay in supervisor mode.
