# Expected cut weight of pairwise independent fair bits

Let `P` be a probability measure
and `X : V → Ω → Bool` measurable bits such that `X a` and `X b` are independent for all distinct
vertices `a` and `b`, and every bit is `true` with probability `1 / 2`. Then the expected cut
weight of `fun v => X v ω` is half the total edge weight of `G`. The edge indicators need not be
independent.
