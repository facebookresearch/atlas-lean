# Schematic instruction-selection tile

A tile carries a rooted operator pattern (its
root is not a hole), a natural-number priority, and a fixed natural-number cost. Its
instruction template receives the matched tree, the optional result temporary (`none` for a
statement), and the ordered list of hole addresses. Addresses are lists of natural numbers.
