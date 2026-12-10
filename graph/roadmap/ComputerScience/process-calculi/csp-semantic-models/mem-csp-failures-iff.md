# Failure membership

A pair `(s, X)` is a failure of `p` exactly when `s` is an ordinary
word with an optional final termination signal and a saturated run along `s` reaches a state `q`
such that `s` ends in termination, or `q` has neither a silent nor a termination step and offers
no label in `X`, or `q` offers termination and `X` omits the termination signal.
