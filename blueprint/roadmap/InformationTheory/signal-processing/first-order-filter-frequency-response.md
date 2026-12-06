# Filters and frequency response

Frequency response of the first-order low-pass filter `1 / (1 + sτ)` and its
complementary high-pass filter `sτ / (1 + sτ)`, for a positive real time constant `τ`, given by
`firstOrderLowPass (ω * τ)` and `firstOrderHighPass (ω * τ)`.
Their squared gains are complementary, their phases have the stated arctangent formulas,
and each gain is `1 / √2` exactly at `|ω| = 1 / τ`, with the signed corner phases.
The decibel responses have the stated limits and logarithmic asymptotes, whose slopes
are respectively `-20` and `20` decibels per decade.

Here `atAbsInfinity` means `|ω| → ∞`. The optional `phase` assigns no phase to a zero
response. High-pass decibels near zero use a punctured neighborhood, since decibels
are physically defined only for nonzero gain.

## Sources

- K. J. Åström and R. M. Murray, *Feedback Systems: An Introduction for Scientists and Engineers*, 2nd ed., Princeton University Press, 2021, electronic edition v3.0i, §9.6, Figure 9.14a and the following Bode approximations, p. 9-32, treat the low-pass system `G(s) = a / (s + a)`, `a > 0`. Here `a = 1 / τ`; the statement also treats its complementary high-pass response. See http://fbsbook.org.
