# Maximum of the abundance likelihood

For a finite clone type, counts `a` with
`0 < ∑ k, a k` and abundances `x` with `0 ≤ x k` for every `k` and `∑ k, x k = 1`, the
multinomial mass of the counts satisfies `multinomialReal (∑ k, a k) x a ≤
multinomialReal (∑ k, a k) (fun k => a k / ∑ l, a l) a`.

## Sources

- Skums, Tsyvina and Zelikovsky, Bioinformatics 35 (2019) i398–i407, proof of Proposition 1 (derived: the source writes `x_i = a_i`).
