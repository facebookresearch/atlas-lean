# The power basis of a monic polynomial quotient

Let $A$ be any commutative ring and $f\in A[x]$ a monic polynomial. The power basis of $\operatorname{AdjoinRoot}(f)=A[x]/(f)$ has generator the class of $x$, dimension $\operatorname{natDegree}(f)$, and basis

$$
1,x,\ldots,x^{\operatorname{natDegree}(f)-1}.
$$

This basis is indexed by $0\le i<\operatorname{natDegree}(f)$; when its dimension is zero, it is empty and the quotient is the zero module.

## Sources

- The mathlib Community, mathlib4 at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [checked source](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/AdjoinRoot.lean), AdjoinRoot.powerBasis', exact source declaration at line 737; full defining fields or proof inspected.
