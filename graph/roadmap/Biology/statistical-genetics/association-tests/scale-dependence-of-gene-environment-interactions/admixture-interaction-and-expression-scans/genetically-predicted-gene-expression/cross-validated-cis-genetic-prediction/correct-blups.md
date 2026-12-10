# Correct BLUPs

Apply the leave-one-out correction to triples of fitted prediction, smoother diagonal
and covariate residual. The counter counts scalar arithmetic in a unit-cost model:
one multiplication, two subtractions and one division for each input triple.
