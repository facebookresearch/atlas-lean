# Nipkow Insert eq of gt

If splaying `x` in `t` gives root `a` with left subtree `l` and right
subtree `r`, and `a < x`, then inserting `x` gives `.node x (.node a l .nil) r`.
