# The run of `approx` on $L$-bit words

Let $L$ be the length of `encodeInput`, and
$0 < \varepsilon$. Every intermediate maximum of `maxFit` is below $2^L$, and the run of
`ProfitDP.solveCore` on the loaded weight and value arrays and the rounded profit array that
`approx` writes is `RunWithin` $2^L - 1$: every index into an array, the profit sums, the item
data and profits read, every cell of the computed table and every candidate formed from it,
every intermediate result of the scan, the state of the reconstruction at every row, and the
reported value are below $2^L$. When $M > 0$, `approx` runs `solveCore` on exactly these arrays
(`approx_ret_of_ne_zero`).
