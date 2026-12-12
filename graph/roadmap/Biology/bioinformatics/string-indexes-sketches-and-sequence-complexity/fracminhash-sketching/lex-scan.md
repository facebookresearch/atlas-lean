# Least-rotation scan of Algorithm 1

For $k \ne 0$ and a word `x` of length $k$ over `Fin σ`,
`lexScan x` is `scanLoop x (2 * k - 1) 1 0`: the loop over positions $j = 1, \dots, 2k - 1$ of lines
10–14, started with counter $i = 0$ (line 9), whose answer is `false` when the loop ends (line 15).
The first component is the answer, the second the number of iterations executed, and the state of
the loop is the pair $(j, i)$.

## Sources

- D. Pellow, L. Pu, B. Ekim, L. Kotlar, B. Berger, R. Shamir and Y. Orenstein, *Efficient minimizer orders for large values of k using minimum decycling sets*, Genome Research 33 (2023), 1154–1161, Methods, Decycling-set-based minimizer orders, Algorithm 1, lines 9–15.
