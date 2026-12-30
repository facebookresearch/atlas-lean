# A level set as a local implicit graph

Let $E_1,E_2,F$ be Banach spaces over a real- or complex-like field, and $f:E_1×E_2→F$. Suppose $f$ is $C^n$ at $u=(a,b)$, for a nonzero regularity order $n$. At $n=∞$ this means that for each finite order $k$ there is a neighbourhood of $u$ on which $f$ is $C^k$; the neighbourhood may depend on $k$. The separate order $n=ω$ denotes analytic regularity. Assume its partial derivative in the second variable at $u$ is a continuous linear isomorphism $E_2→F$. For the associated implicit function $ψ:E_1→E_2$, every $(x,y)$ in some neighbourhood of $u$ satisfies $f(x,y)=f(u)$ if and only if $ψ(x)=y$.

## Idea

For $f(x,y)=y^2-x$ near $(1,1)$ the appropriate graph is the positive square root. A local description is essential: near $(1,-1)$ the same level selects the other branch.

## Statements

- [Solving a level-set equation for the second variable](solving-a-level-set-equation-for-the-second-vari.md) (`ContDiffAt.eventually_apply_eq_iff_implicitFunction`)

## In Mathlib

- [`HasStrictFDerivAt.eventually_apply_eq_iff_implicitFunctionOfProdDomain`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/ImplicitFunction/ProdDomain.lean#L103 "HasStrictFDerivAt.eventually_apply_eq_iff_implicitFunctionOfProdDomain") — The strict-differentiability variant on a product domain also requires an invertible derivative in the second variable.
