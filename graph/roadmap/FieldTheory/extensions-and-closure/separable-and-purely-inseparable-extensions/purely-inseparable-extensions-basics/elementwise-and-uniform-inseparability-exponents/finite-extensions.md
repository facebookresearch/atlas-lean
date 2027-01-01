# Finite purely inseparable extensions have a uniform exponent

Let $L/K$ be a finite-dimensional purely inseparable extension of fields. Put $q=p$ in characteristic $p>0$ and $q=1$ in characteristic zero. There is a single nonnegative integer $E$ such that

$$a^{q^E}\in K\qquad\text{for every }a\in L,$$

where $K$ denotes its image in $L$. The bound is independent of $a$. In positive characteristic, if $e(a)$ is the least $n$ for which $a^{q^n}\in K$, then $q^{e(a)}$ is the degree of the minimal polynomial of $a$ and is at most $[L:K]$. Thus one bound works for all the element exponents. In characteristic zero pure inseparability makes the extension trivial, and $E=0$ works. The assertion is existence of a common exponent, not an equation between the extension degree and $q^E$.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [IsPurelyInseparable.hasExponent_of_finiteDimensional](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/PurelyInseparable/Exponent.lean#L213 "IsPurelyInseparable.hasExponent_of_finiteDimensional").
