# New-curve structural invariants for one DIMINISH step

Given `r` concave and continuous
on `[0, 1]` with `r(0) = 0`, `1 < v < U ≤ γ`, `lam > 0`, `D ≥ 0`, `exp (-D) * lam - (1 - exp
(-D)) > 0`, `(valueLaw r).real (Iio p) < 1` on `(0, U)`, linear odds `odds r p = p / lam` on
`(0, v]`, strict monopoly `p / (1 + odds r p) < v / (1 + v / lam)` on `(v, U)`, positive
denominator `exp (-D) * p - (1 - exp (-D)) * odds r p > 0` on `(0, U)`, and (C1) on `(0,
sellQuantile r v)`, put `d = exp (-D)` and `Yb(p) = JQTopAtom.topOdds (1 - d) d p (odds r p)`.
Then `rb = curveOfOdds U Yb` satisfies concavity, continuity, `rb 0 = 0`, maximizer `qb = 1 / (1
+ Yb v) ∈ [0, 1]` with `rb qb = v * qb`, `1 - qb = diminishCDF D v (1 - sellQuantile r v)`, (C1)
on `(0, qb)`, and `rightSlope rb u ≤ γ` on `(0, 1)`. The pointwise and integral lower comparison
hypotheses on `rb` remain inputs to `lemma20_E1_diminish`.

## Sources

- Y. Jin, P. Lu, Q. Qi, Z. G. Tang and T. Xiao, *Tight Approximation Ratio of Anonymous Pricing*, Proc. 51st STOC (2019), pp. 674–685; arXiv:1811.00763v1, §5.3–5.5 (Algorithm 3 DIMINISH, Lemmas 16.2, 18, 19; this bundled curve invariant lemma is derived here).
