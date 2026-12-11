# Fisher's sampling times

**Fisher's sampling times** (da Silva, Jamshidpey and Tavaré 2024, Section 4.2): for sample
sizes `n 0, n 1, …` with cumulative totals `l_i = n 0 + ⋯ + n (i - 1)` (`l_0 = 0`), the time
`t_i = log (θ + l_i) - log θ`, at which `θ (e^{t_i} - 1) = l_i` (`mul_exp_fisherTime_sub_one`).
The `i`-th sample, counted from `0`, is taken in the window `(t_i, t_{i + 1})`. Meant for
`0 < θ`.
