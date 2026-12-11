# Skew Cost

The totalized natural-number cost of a skew-heap history
operation. `skewCost .empty ss = 1` for every argument list `ss`;
`skewCost (.insert a) [t] = T_merge (.node .leaf a .leaf) t + 1`;
`skewCost .delMin [t] = T_delMin t + 1`; and
`skewCost .merge [t1, t2] = T_merge t1 t2`. Every other
operation/argument-list pair has cost `0`. These are
recursive-equation counts with the stated added constants, not
wall-clock runtime. (T. Nipkow, "Amortized Complexity", AFP 2014,
`Skew_Heap_Analysis.thy`, with the arity-mismatched cases totalized
as stated.)
