# Equality of unital operations under interchange

Let $X$ be a set with binary operations $\star$ and $\diamond$. Suppose $e$ is a two-sided identity for $\star$ and $u$ is a two-sided identity for $\diamond$. The two identities are not assumed equal. Suppose that for all $a,b,c,d\in X$,

$$
(a\diamond b)\star(c\diamond d)=(a\star c)\diamond(b\star d).
$$

Then the operations coincide: $a\star b=a\diamond b$ for all $a,b\in X$.

## Sources

- The Mathlib Community, *mathlib4*, [`EckmannHilton.mul`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/EckmannHilton.lean#L63-L68), revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, with hypotheses on lines 38 and 45–49.
