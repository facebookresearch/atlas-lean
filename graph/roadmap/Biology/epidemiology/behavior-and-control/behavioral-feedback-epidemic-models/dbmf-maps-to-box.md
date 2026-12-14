# The box is invariant under the activity-driven SIS DBMF map

Let `P` be parameters of the
activity-driven SIS epidemic with the hypotheses of `dbmf_threshold` and
`β n (d_avg + d_max) / (n - 1) ≤ 1`, where `d_avg = ∑_d m_d deg d` (`avgDegree`) and `d_max` is
the largest degree (`maxDegree`); divisions use the convention `x / 0 = 0`, so for `n = 1`, where
every degree is `0`, the condition reads `0 ≤ 1`. Then the DBMF map (`dbmfMap`) sends the box
`[0, 1]^ι` into itself: each row sum of `B` is at most `β n (d_avg + d_max) / (n - 1)`.

Derived here, not the source's: Proposition 4.4 of A. R. Hota, T. Sneh and K. Gupta,
arXiv:2011.00445v2, states the invariance under `β (d_avg + d_max) ≤ 1`, under which it fails:
in the test file, `n = 3`, one class of degree `1` and `π_{d,S} = π_{d,X} = 1`, with `β = 1/2` and
`δ = 1/10000`, send `9/10` to `1.00116`.
