# Shape decomposition of `𝐃_g`

**Shape decomposition of `𝐃_g`** (Li–Reidys 2016, Theorem 7 and Corollary 2, equations (7)
and (9)): for `g ≥ 1`, `λ ≥ 1`, `r ≥ 1` and `λ ≤ r + 1`, in `ℚ⟦x, y⟧`,

`𝐃_g = 𝐃_0 𝐒_g((x²y)^r 𝐃_0² / (1 - x²y - (x²y)^r (𝐃_0² - 1)))`

and

`𝐃_g = (𝐀 / 𝐁) 𝐂_g((x²y)^r 𝐀 / 𝐁²)`,

where `𝐒_g` and `𝐂_g` are the generating functions of shapes and of linear chord diagrams of
genus `g` (`shapeSeries g` and `MetaMathlibExt.HarerZagier.chordSeries g`), substituted by
`PowerSeries.subst`.

## Sources

- T. J. X. Li and C. M. Reidys, *Statistics of topological RNA structures*, arXiv:1606.06956 (2016), Theorem 7, equation (7), and Corollary 2, equation (9).
