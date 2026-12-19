# Evaluation of a finite product of multivariate polynomials

Let $R$ be a commutative semiring with identity, $\sigma$ any set of variables, $T$ a finite index set and $P_j\in R[X_s:s\in\sigma]$ for $j\in T$. For every point $u:\sigma\to R$,

$$
\left(\prod_{j\in T}P_j\right)(u)=\prod_{j\in T} P_j(u).
$$

Both sides are $1$ for empty $T$.

## Sources

- Mathlib, [`MvPolynomial.eval_prod`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/MvPolynomial/Eval.lean#L298-L299), `Mathlib.Algebra.MvPolynomial.Eval`, revision `fc4f59e577fe`.
