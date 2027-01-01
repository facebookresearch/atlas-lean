# Core of a partial linear map

Let $R$ be a commutative ring and let $E$ and $F$ be $R$-modules. Give $R$, $E$ and $F$ topologies such that addition and scalar multiplication on each module are continuous. Let $T:D(T)\to F$ be linear on a submodule $D(T)$ of $E$.

A submodule $S$ of $E$ is a *core* of $T$ if and only if

$$
S\subseteq D(T)\qquad\text{and}\qquad \overline{T|_S}=T.
$$

Here the restriction has domain $S\cap D(T)$, and equality includes equality of domains as well as of values. The bar follows the convention in [Closure of a partial linear map](closure-of-a-partial-linear-map.md): it leaves a nonclosable map unchanged. The definition assumes neither that $T$ is closed nor that $D(T)$ is dense.

## Sources

- Pinned Mathlib: [the two conditions for a core](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Algebra/Module/LinearPMap.lean#L140-L143 "LinearPMap.HasCore") and [restriction of the domain](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/LinearPMap.lean#L764-L771 "LinearPMap.domRestrict").
