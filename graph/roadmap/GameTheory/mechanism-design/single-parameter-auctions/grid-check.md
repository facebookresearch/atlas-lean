# The rational grid certificate

The Boolean `gridCheck den K A g l` tests both
`1 ≤ gridD l 0` and `gridLoop den A (gridC g) (gridD l) K 0`. At each cell it compares the
rounded sale bound times the cell's upper endpoint, plus the accumulated rounded tail bounds,
with `A`. The inputs `A`, `g m i`, and `l k i` are rational numbers; the probability and
support assumptions for auction revenue are those of `reserveRevenue_le_of_gridCheck`.
