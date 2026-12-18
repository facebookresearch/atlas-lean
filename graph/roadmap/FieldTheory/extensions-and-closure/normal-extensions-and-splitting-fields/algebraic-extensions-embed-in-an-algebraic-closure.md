# An algebraic extension embeds in an algebraic closure of its base

Given an algebraic extension $E/F$ and an algebraic closure $\Omega$ of $F$, there exists a field embedding $E\to\Omega$ whose restriction to $F$ is the prescribed inclusion. The extension $E/F$ need not be finite.

## Remarks

Mathlib constructs an algebra homomorphism into an algebraically closed field more generally: its base and source may be commutative integral domains, the source must be algebraic over the base, and the source and target must both be torsion-free as modules over the base.

## Sources

- The Stacks Project, *Fields*, [Lemma 9.10.5](https://stacks.math.columbia.edu/tag/09GU), revision 58aa52616ac4dd2abbe09658e4f090f126371076.
- Pinned Mathlib: [IsAlgClosed.lift](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/IsAlgClosed/Basic.lean#L365 "IsAlgClosed.lift").
