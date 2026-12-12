# Div2 in bounds even

`div2_in_bounds_even`: for a Braun node `Node l x r` and an even `n`
with `2 ≤ n ≤ numNodes (Node l x r)`, the recursive index `n / 2`
satisfies `1 ≤ n / 2 ≤ numNodes l`, so it is in range for the left
child.
