# Distinguisher

A distinguisher for a batch of `n` individual–outcome pairs is a randomized test with
output in `{0, 1}`. With no access it sees only the batch; with sample access it also sees the
`n` predictions, in `[0, 1]`, at the batch's individuals; with oracle access it is a randomized
oracle program that may query the predictor at any individual, getting values in `[0, 1]` and
choosing each query from the previous answers; with code access it also sees a `k`-bit
description.
