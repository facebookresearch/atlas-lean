# Nipkow Insert eq of lt

If splaying `x` in `t` gives root `a` with left subtree `l` and right
subtree `r`, and `x < a`, then inserting `x` gives `.node x l (.node a .nil r)`.
