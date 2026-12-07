# Next state of a reset-enable register

For a stored word `q`, sampled reset `r`, sampled
enable `e` and sampled data word `d` of width `w`, the word stored after the edge is the all-zero
word when `r` is true, `d` when `r` is false and `e` is true, and `q` when both are false.
