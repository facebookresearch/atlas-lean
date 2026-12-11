# Corrected Intercept

The intercept corrected from the old prior `p` to the new prior `q`, relative to the last
dose: `αᵢ + ln(p_last / pᵢ) - ln(q_last / qᵢ)`, as in Eq. (26) of Jetka et al. (2019). Division
by `0` is `0` and `ln 0` is `0`; at the last dose the value is `α_last`.
