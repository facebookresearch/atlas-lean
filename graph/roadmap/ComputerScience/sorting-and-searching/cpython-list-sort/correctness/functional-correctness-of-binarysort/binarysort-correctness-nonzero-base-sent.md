# Binarysort correctness nonzero base sentinel regression

Executable nonzero-base/frame regression on the actual traced evaluator:
only `[1,4)` is sorted, both sentinel entries are unchanged, and equal keys
retain origin order inside the target range.
