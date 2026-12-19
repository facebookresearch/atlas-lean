# Eval

Evaluate the two-pass shifted softmax with the prescribed relative errors. The caller chooses
`k`; the error bound applies when it indexes a largest input. Real division is totalized, but
under errors of magnitude strictly below one the modeled denominator is positive.
