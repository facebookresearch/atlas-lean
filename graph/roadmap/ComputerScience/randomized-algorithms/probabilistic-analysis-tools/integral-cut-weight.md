# Linearity for the random cut weight

Let `P` be a finite measure on `Ω` and
`X : V → Ω → Bool` measurable bits at the vertices of `G`. The integral over `P` of the cut weight
of `fun v => X v ω` is the sum over all edges `e` of `G` of `w e` times the `P`-mass of the event
that `X` cuts `e`. No independence is assumed. For a probability measure, this says that the
expected cut weight is the sum over the edges of the weight times the probability that the edge is
cut.
