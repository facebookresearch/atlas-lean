# The maximal bias lies in `(0, 1)`

For any task metric `d` and probability
distributions `S` and `T` on a finite set of individuals (nonnegative entries summing to `1`),
`0 ≤ maximalBias d S T ≤ 1` (Dwork et al. (2012), the remark after Definition 3.2). No
hypothesis on `d` is needed: if some binary classifier is individually fair, then `0 ≤ d` and
the constant classifiers give the value `0`, and otherwise the value is the junk value `0`.
