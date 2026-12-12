# Model

The model's objects and laws, with time in days. Counts `S_k`, `I_k`, `R_k` start from the
input's initial counts; the incidence `incidence a k = λ(k) S_k I_k / N` is the new incidence on day
`k + 1`, with the joined rate `λ` read at day `k`; the removals are `μ I_k`; the Euler updates are
`S_{k+1} = S_k - incidence a k`, `R_{k+1} = R_k + μ I_k`, `I_{k+1} = I_k + incidence a k - μ I_k`;
and `S_k + I_k + R_k = N`. Base functions solve the SIR system with rate `rates 0`, recovery rate
`μ` and population `N` (`SIR.IsSolution`) from the same counts. The unmodulated reports are
`dailyAt (incidence a) (t - D)` and the reports are `weekly a t` times them. The report, observation
and posterior fields and the five property fields (linearised growth, delay locality, the two
turning fields and the transient dip) hold under the hypotheses stated in the docstring of
`discreteTimeSIRModel`. The observations, the posterior and the base functions for `t < 0` are not
constrained outside those hypotheses.
