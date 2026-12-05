# Serving repeated requests to the root without moves

Let `start` be a strict full BST
on `n > 0` keys with root `key`. A list of `m` requests to `key` is served by a plan with one
empty operation list per request. The final tree is `start` and the total normalized cost is
`m`, including zero cost for the empty request list and plan.
