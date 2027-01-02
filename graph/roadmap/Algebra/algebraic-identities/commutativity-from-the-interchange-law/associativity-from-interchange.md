# Associativity from the interchange law

Let $\star$ and $\diamond$ be binary operations on a set $X$, each with a two-sided identity. The identities need not be specified as the same element. Assume the interchange law

$$
(a\diamond b)\star(c\diamond d)=(a\star c)\diamond(b\star d)
$$

for all $a,b,c,d\in X$. Then $\diamond$ is associative: for all $a,b,c\in X$,

$$
(a\diamond b)\diamond c=a\diamond(b\diamond c).
$$

## Sources

- The Mathlib Community, *mathlib4*, [`EckmannHilton.mul_assoc`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/EckmannHilton.lean#L81-L82), revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, with hypotheses on lines 38 and 45–49.
