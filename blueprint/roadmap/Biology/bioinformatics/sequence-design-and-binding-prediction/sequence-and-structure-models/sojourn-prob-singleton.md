# A single state produces geometric segments

Let `h` be an HMM with finite state set `S`
and real transition weights `a`, let `p : ℝ`, and let `s` be a state whose transition weights sum
to `1`, `∑_t a(s, t) = 1`, with self-transition weight `a(s, s) = 1 - p`. Then for every `d : ℕ`,
`sojournProb h {s} s d = geometricTrialsPMF p d`, which is `p (1 - p) ^ (d - 1)` for `d ≥ 1` and
`0` for `d = 0`.

## Sources

- S. M. Reynolds, L. Käll, M. E. Riffle, J. A. Bilmes and W. S. Noble, *Transmembrane topology and signal peptide prediction using dynamic Bayesian networks*, PLoS Comput. Biol. 4(11) (2008), e1000213, Background, "Duration modeling".
