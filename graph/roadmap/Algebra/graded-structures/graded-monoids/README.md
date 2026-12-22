# Graded monoids

For an additive monoid $I$ of indices and a family of types $A_i$, a graded monoid has a unit in $A_0$ and multiplication sending a pair from $A_i$ and $A_j$ into $A_{i+j}$. On elements tagged with their grades the unit acts as a two-sided identity and multiplication is associative. The structure also specifies natural powers, given by repeated multiplication by default. For $a\in A_i$ and $n\in\mathbb{N}$ the power belongs to $A_{ni}$, where $ni$ is the sum of $n$ copies of $i$. For the tagged element $x=(i,a)$ the power laws are $x^0=1$ and $x^{n+1}=x^n\cdot x$.

## Idea

The tagged union keeps track of each product without requiring addition of terms from different grades. A degree-preserving map must respect the tags as well as any algebraic operations it preserves.

## Statements

- [Graded monoids](statement.md) (`GradedMonoid.GMonoid`)
