# Odd natural powers attain every field element

Let $F$ be a real closed field, and let $n$ be an odd natural number. For every $a\in F$ there exists $r\in F$ such that

$$a=r^n.$$

Equivalently, the binomial $T^n-a$ has a root in $F$. The assertion includes $a=0$; neither a sign condition on $a$ nor a chosen order on $F$ is required. It is an existence assertion, with no distinguished choice of $r$.

## Sources

- Markus Schweighofer, [*Real Algebraic Geometry, Positivity and Convexity*](https://arxiv.org/pdf/2205.04211v1), arXiv:2205.04211v1, Definition 1.4.9, p. 14, gives the odd-degree polynomial condition; the displayed assertion is its specialization to a binomial.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [IsRealClosed.exists_eq_pow_of_odd](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/IsRealClosed/Basic.lean#L81 "IsRealClosed.exists_eq_pow_of_odd").
