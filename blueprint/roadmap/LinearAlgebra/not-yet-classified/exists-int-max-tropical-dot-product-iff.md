# Tropical Integer Image

A real matrix with zero last row and noninteger entries in the other rows has an integer
max-plus image iff one can delete a column `k` and find a nonpositive real vector on the remaining
columns whose max-plus image in each non-last row is an integer at least as large as the
corresponding entry of column `k`. The last row is omitted from the reduced system. Products
are rowwise dot products in `MaxTropical (WithBot ℝ)`.

With no columns, neither side holds. With one column and at least one non-last row, deletion
leaves an empty dot product in that row, which is tropical zero and cannot equal any embedded
integer. The column typicality assumption of the three-row case implies nonintegrality in the
non-last rows when the last row is zero.
