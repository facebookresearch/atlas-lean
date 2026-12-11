# Every square has a root for each nonzero integer exponent

Let $F$ be a real closed field and $a$ a square in $F$. For every nonzero integer $k$, there exists $r\in F$ such that

$$a=r^k.$$

For a negative exponent and $a\ne0$ this uses ordinary reciprocal powers of a nonzero element. The formal statement also allows $a=0$ when $k<0$: field inversion is extended by $0^{-1}=0$, so $r=0$ satisfies the equality under that convention. No compatible order is supplied or needed.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [IsRealClosed.exists_eq_zpow_of_isSquare](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/IsRealClosed/Basic.lean#L103 "IsRealClosed.exists_eq_zpow_of_isSquare").
