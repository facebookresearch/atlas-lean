# Which integer residue classes are units?

Fix a positive integer $n$ and an integer $a$. The class of $a$ in $\mathbb Z/n\mathbb Z$ has a multiplicative inverse if and only if $\gcd(a,n)=1$, where the gcd is taken to be nonnegative.

## Remarks

The Mathlib theorem allows any natural-number modulus and expresses coprimality by a Bézout identity over the integers.

## Sources

- Victor Shoup, [*A Computational Introduction to Number Theory and Algebra*](https://shoup.net/ntb/ntb-v2.pdf), version 2 (2008), §7.1.1, Example 7.11, p. 170.
- The mathlib Community, *mathlib4* at revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [ZMod.isUnit_intCast_iff_isCoprime](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/ZMod/Units.lean#L168 "ZMod.isUnit_intCast_iff_isCoprime").
