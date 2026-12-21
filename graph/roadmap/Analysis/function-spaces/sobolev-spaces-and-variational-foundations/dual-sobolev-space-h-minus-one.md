# Dual Sobolev space H^{-1}(U)

The negative-order Sobolev space $H^{-1}(U)$ is the continuous dual space of the zero-boundary Hilbert space $H^1_0(U)$ equipped with its dual operator norm.

Let $U \subseteq \mathbb{R}^n$ be an open set. Define $H^{-1}(U) = (H^1_0(U))'$, the Banach space of all bounded linear functionals $f : H^1_0(U) \to \mathbb{R}$, with dual pairing $\langle f, v \rangle = f(v)$ for $v \in H^1_0(U)$ and norm

$$
\|f\|_{H^{-1}(U)} = \sup \bigl\{ \langle f, v \rangle : v \in H^1_0(U),\; \|v\|_{H^1(U)} \le 1 \bigr\},
$$

where $\|v\|_{H^1(U)} = \bigl(\int_U |v|^2 + |Dv|^2\,dx\bigr)^{1/2}$.

Identifying $L^2(U)$ with its own dual via the $L^2$ inner product yields the Gelfand (rigged Hilbert) triple

$$
H^1_0(U) \hookrightarrow L^2(U) \hookrightarrow H^{-1}(U)
$$

with continuous and dense embeddings, where $g \in L^2(U)$ acts on $v \in H^1_0(U)$ by $\langle g, v \rangle = \int_U g(x) v(x)\,dx$.

## Depends on

- [Sobolev space $H^1_0(U)$](../../partial-differential-equations/elliptic-equations/weak-solutions-of-elliptic-equations/mem-h10-on.md)
- [Sobolev norm `‖f‖_{W^{k,p}(U)}`](../sobolev-classes-on-space-time-cylinders/sobolev-norm.md)

## Proof depends on

- [W^{k,p}_0(U) and the dual of W^{1,p}_0(U)](zero-boundary-sobolev-space-wkp0.md)
- [Completeness of Sobolev spaces on open domains](completeness-of-sobolev-spaces-on-domains.md)
- [Sobolev space $H^1_0(U)$](../../partial-differential-equations/elliptic-equations/weak-solutions-of-elliptic-equations/mem-h10-on.md)

## Sources

- [L. C. Evans, *Partial Differential Equations*, 2nd ed., AMS, 2010](https://doi.org/10.1090/gsm/019), Section 5.9.1, pp. 298–299.
- [H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*, Springer, 2011](https://doi.org/10.1007/978-0-387-70914-7), Section 9.4, Remark 20, p. 291.
