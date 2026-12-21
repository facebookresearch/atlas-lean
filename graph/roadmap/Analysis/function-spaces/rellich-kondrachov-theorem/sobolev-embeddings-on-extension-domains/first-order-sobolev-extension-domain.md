# First-order Sobolev extension domain

Fix $1\le p\le\infty$. An open set $\Omega\subseteq\mathbb R^n$ is an **extension domain for $W^{1,p}$** if there is a bounded linear operator

$$
E:W^{1,p}(\Omega)\longrightarrow W^{1,p}(\mathbb R^n)
$$

such that $(Eu)|_\Omega=u$ almost everywhere for every $u\in W^{1,p}(\Omega)$. Boundedness means that one finite $C=C(n,p,\Omega)$ works in $\|Eu\|_{W^{1,p}(\mathbb R^n)}\le C\|u\|_{W^{1,p}(\Omega)}$ for all $u$. The norm includes the function and its first weak partial derivatives. This is an operator on the full space, not just the closure of compactly supported smooth functions. The definition is for the specified exponent and does not require $Eu$ to have compact support.

## Depends on

- [Euclidean space $\mathbb{R}^n$](../../sobolev-embedding-theorem/e.md)
- [Sobolev class `W^{k,p}(U)`](../../sobolev-classes-on-space-time-cylinders/mem-sobolev-on.md)
- [Sobolev space $W^{k,p}(\mathbb{R}^n)$](../../sobolev-embedding-theorem/mem-sobolev-wk.md)
- [Sobolev norm `‖f‖_{W^{k,p}(U)}`](../../sobolev-classes-on-space-time-cylinders/sobolev-norm.md)
- [Bounded linear operator between normed spaces, and its operator norm](../../../operator-theory/bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md)

## Sources

- Juha Kinnunen, *Sobolev Spaces* (Aalto University, 2026), [§3.6, Definition 3.42, p. 84](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=87).

## Related topics

- [Sobolev extension theorem on bounded C¹ domains](../../sobolev-spaces-and-variational-foundations/sobolev-extension-theorem.md)
- [Stein's universal Sobolev extension theorem on Lipschitz domains](../../sobolev-spaces-and-variational-foundations/stein-universal-sobolev-extension.md)
