# Coefficient Diagonal Action insertion

Let R be commutative, L an R-Lie algebra and M a left
L-module whose Lie action is compatible with its R-module structure.
Put E=ExteriorAlgebra_R(L), P=E⊗\_R M,
T_x=ad_x⊗id+id⊗[x,−], and c_x(a⊗m)=ι(x)a⊗m.
For p∈P, T_x(c_y p)=c\_\{[x,y]\}p+c_y(T_x p).

## Remarks

In general, if $f, g \colon N \to N'$ are semilinear maps of modules such that $f = g$, then $f(n) = g(n)$ for every $n \in N$.

## Sources

- Mathlib, [`LinearMap.congr_fun`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Module/LinearMap/Defs.lean#L306 "LinearMap.congr_fun"), for the remark.
