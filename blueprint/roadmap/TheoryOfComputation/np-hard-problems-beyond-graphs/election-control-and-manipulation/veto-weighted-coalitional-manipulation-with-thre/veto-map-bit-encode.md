# Veto Map bit Encode

For every list of PARTITION weights `as` with sum `s`, the map sends `bitEncode as` to the
encoded election with votes `([1, 2, 0], s)`, `([0, 2, 1], 1)` and `([0, 1, 2], 1)`,
manipulator weights `as.map (2 * ·)` in input order, and preferred candidate `0`.
