# The operator norm is approached on the open unit ball

Let $E$ and $F$ be real normed spaces and $T : E \to F$ a bounded linear map with operator norm $\|T\| = \inf\{c \ge 0 : \|Tx\| \le c\|x\| \text{ for all } x\}$. For every real $r < \|T\|$ there is $x \in E$ with $\|x\| < 1$ and $r < \|Tx\|$.

## Depends on

None beyond the definitions on this page.

## Proof depends on

None beyond the statement prerequisites. If $r < 0$, take $x = 0$. Otherwise, if no such $x$ existed, then scaling would give $\|Tx\| \le r'\|x\|$ for every $r' > r$ and every $x$, so $\|T\| \le r$.

## Sources

- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842, `ContinuousLinearMap.exists_lt_apply_of_lt_opNorm`, https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Normed/Operator/NNNorm.lean#L186-L191. Mathlib states it over densely normed fields for semilinear maps, which covers real linear maps between real normed spaces.
