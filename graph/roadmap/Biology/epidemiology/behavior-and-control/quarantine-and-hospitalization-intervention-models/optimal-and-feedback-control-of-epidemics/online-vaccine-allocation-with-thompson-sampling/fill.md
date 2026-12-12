# Fill

Greedy filling of a list of regions with budget `B`, losses `l`, caps `cap` and costs `C_i` (the
cost of region `i`): the empty list allocates zero everywhere; for a list `i :: rest`, region `i`
gets `a = min(max(0, cap_i), max(0, B) / C_i)` if `l_i < 0` and `a = 0` otherwise, and the other
values are those of filling `rest` with the remaining budget `B - C_i a`. For positive costs `C_i`,
the clamps keep `a` nonnegative when a cap or the budget is negative; division uses `x / 0 = 0`.
