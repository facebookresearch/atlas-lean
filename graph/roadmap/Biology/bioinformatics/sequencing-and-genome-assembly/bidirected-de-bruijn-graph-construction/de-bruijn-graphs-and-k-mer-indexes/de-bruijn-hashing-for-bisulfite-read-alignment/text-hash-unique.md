# Text Hash unique

For `0 < w` and `m ≤ n`, the width-`w` window equations determine every coordinate of a text
hash of length `n - m + w` uniquely. Here `n` is the length of the text, `h` sends words of
length `m` to words of length `w`, and the equations ask that the window at each offset
`i ≤ n - m` be the value of `h` on the text's length-`m` window at `i`.
