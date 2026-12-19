# Rejection and retry size

For a positive step size and tolerance, if the scaled
error exceeds the tolerance the trial does not advance. It returns the predicted retry
size when `predictFactor` is defined, and no size otherwise.
