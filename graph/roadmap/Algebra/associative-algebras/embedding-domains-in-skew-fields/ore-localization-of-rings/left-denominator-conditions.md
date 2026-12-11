# The two conditions for left Ore denominator data

Let $M$ be a monoid, not assumed commutative, and $S$ a submonoid. Left Ore data on $S$ consist of chosen common left multipliers for pairs $(r,s)\in M\times S$, together with left reversibility. Such data exist if and only if both of the following assertions hold:

- For $x,y\in M$ and $s\in S$, if $xs=ys$, there exists $u\in S$ with $ux=uy$.
- For $r\in M$ and $s\in S$, there exist $a\in M$ and $u\in S$ with $ur=as$.

Only $u$ is required to be in $S$ in the second condition. No addition or zero element is needed for this test.

## Sources

- Zoran Škoda, [*Noncommutative localization in noncommutative geometry*](https://arxiv.org/pdf/math/0403276v2), arXiv:math/0403276v2 (1 March 2005), §§4.1–4.3, p. 15, for the monoid conditions and the distinction between the common-multiple condition alone and a left denominator set. The declaration expresses the existence of choices for the multipliers.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [OreLocalization.nonempty_oreSet_iff](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/OreLocalization/OreSet.lean#L47 "OreLocalization.nonempty_oreSet_iff").
