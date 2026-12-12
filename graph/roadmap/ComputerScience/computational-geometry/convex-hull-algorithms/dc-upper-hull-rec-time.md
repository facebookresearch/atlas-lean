# Recursion running time

On at most three points, the brute-force running time.
Otherwise $n$ for the split, plus the recursion running times of the two halves, plus the merge
running time of the two chains that `dcUpperHullRec` returns for them.
