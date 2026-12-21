# A residue is a unit exactly when its representative is coprime to the modulus

Let $a$ and $n$ be nonnegative integers. The image of $a$ in $\mathbb Z/n\mathbb Z$ has a multiplicative inverse if and only if $\gcd(a,n)=1$. The ring for $n=0$ is $\mathbb Z$; for $n=1$ it is the one-element ring, with $0=1$.

## Sources

- Mathlib, [`ZMod.isUnit_iff_coprime`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/ZMod/Basic.lean#L812-L817), with the [conventions for moduli zero and one](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/ZMod/Defs.lean#L136-L152).
