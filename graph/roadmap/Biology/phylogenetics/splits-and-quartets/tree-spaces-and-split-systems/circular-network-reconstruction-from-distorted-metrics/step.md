# Step

One step of a program on a configuration. The instruction at the program counter acts on stack
`s`, whose head is its top, and every instruction except `branch`, `jump` and `halt` then moves to
the next instruction. `push s q` pushes the rational `q`; `copy s t` pushes the top of `s` onto `t`;
`drop s` pops `s`; `arithmetic s op` replaces the top `y` of `s` and the entry `x` below it by
`op(x, y)`; `branch s yes no` goes to `yes` when the top of `s` is at most `0`, and to `no`
otherwise, without popping; `jump target` goes to `target`. An empty stack reads as `0`. `halt` and
a program counter past the end of the program leave the configuration unchanged; invalid program
counters do not count as successful halts.
