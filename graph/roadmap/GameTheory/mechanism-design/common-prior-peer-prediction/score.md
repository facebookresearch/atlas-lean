# Score

The Bayesian Truth Serum score of a respondent who answers `b` and forecasts `y`, with
prediction weight `α`: `log (x̄_b / ȳ_b) + α * ∑ k, x̄_k * log (y_k / x̄_k)` (Prelec 2004,
Eq. (2)). This total helper accepts arbitrary vectors and any real `α`. It is the score of Eq. (2)
when `freq` and `logGeo` are the statistics of a population with strictly positive answer
frequencies in which every type with positive weight forecasts a strictly positive probability
vector, `y` is a strictly positive probability vector, and `α ≥ 0`. The equilibrium theorem below
uses `α > 0`. With `freq` a
probability distribution and `α > 0`, the module's boundary extension gives `⊥` for a forecast `y`
in the simplex with `y k = 0` at an answer with `freq k > 0` (`score_eq_bot`). For other inputs the
value is not claimed to be a BTS score.
