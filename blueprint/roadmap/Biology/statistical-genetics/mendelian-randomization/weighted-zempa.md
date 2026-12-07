# Weighted ZEMPA

The weighted ZEMPA: the total weight of the valid variants strictly exceeds
the total weight of every group sharing a nonzero bias. Every nonzero value is
compared, a value that no variant takes counting as a group of total weight `0`, so
the valid variants' total weight is also positive. Hartwig, Davey Smith and Bowden
(2017) state it for positive weights (the standardized inverse-variance weights of
their Equation (5), or `1 / L`) as `w_0 > max (w_1, …, w_k)`.
