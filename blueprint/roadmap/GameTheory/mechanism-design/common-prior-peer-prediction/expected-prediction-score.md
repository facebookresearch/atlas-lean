# Expected Prediction Score

The expected real prediction score of a respondent of type `a` with forecast `y`, when the
others report truthfully: `∑ ω, P(ω | a) * ∑ k, x̄_k(ω) * log (y k / x̄_k(ω))`. For every `y` with
strictly positive entries, normalized or not, it is the expectation of the real prediction term
of `score`; it is the source's expected prediction score when `y` is also a probability vector.
