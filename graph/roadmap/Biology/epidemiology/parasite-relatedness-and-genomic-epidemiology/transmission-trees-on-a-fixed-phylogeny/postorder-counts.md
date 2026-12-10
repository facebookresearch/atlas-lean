# A postorder recursion with an operation count

For a rooted binary tree `T`
(`BinaryTree Unit`, whose tips are its `nil` leaves), `postorderCounts T` is a computation in
`TimeM ℕ` returning a pair of natural numbers, computed in one postorder traversal: a tip returns
`(1, 1)`, and a node whose left and right subtrees return `(a, a')` and `(b, b')` returns
`(p, p + a' * b')`, where `p = a * b' + b * a'`. Cost model: each product and each sum of two
natural numbers costs one unit, and nothing else costs anything (pattern matching, the recursive
calls and building the pair are free); a tip costs nothing, and an internal node costs the five
operations it performs, the products `a * b'`, `b * a'` and `a' * b'` and two sums, on top of the
costs of its subtrees.

## Sources

- M. D. Hall and C. Colijn (2019), section "Enumeration of Possible Transmission Trees" and Figure 4, for computing the two numbers at each node from those at its children in a postorder traversal; the operation count is not in the source.
