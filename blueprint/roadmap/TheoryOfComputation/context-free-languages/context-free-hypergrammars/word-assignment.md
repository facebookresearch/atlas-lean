# Word Assignment

The word assignment of the rows `u` to the `k` variables: the word over the
tuple alphabet whose length is the maximum length of every row of `u` (rows
with index `k` or more included; `0` when `u` is empty), and whose `i`-th
letter assigns to each variable `j` the `i`-th letter of row `j` when that row
exists and has one, and padding otherwise. So shorter rows are padded with `#`
at the end, a missing row reads as all padding, and a row with index `k` or
more contributes only to the length: with `k = 1` and rows `[[], [some a]]`
the result is one all-padding letter.
