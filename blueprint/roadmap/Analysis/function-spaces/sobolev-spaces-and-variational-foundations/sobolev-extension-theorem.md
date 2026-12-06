# Sobolev extension theorem on bounded C¹ domains

Every function in $W^{1,p}(U)$ on a bounded $C^1$ domain extends linearly and continuously to a compactly supported function in $W^{1,p}(\mathbb{R}^n)$.

Let $U \subseteq \mathbb{R}^n$ be a bounded open set with $C^1$ boundary, let $V \subseteq \mathbb{R}^n$ be a bounded open set satisfying $\overline{U} \subset V$, and let $1 \le p < \infty$. There exists a bounded linear extension operator

$$
E : W^{1,p}(U) \to W^{1,p}(\mathbb{R}^n)
$$

and a constant $C = C(p, U, V) > 0$ such that for every $u \in W^{1,p}(U)$:

1. $Eu = u$ almost everywhere in $U$;
2. $\operatorname{supp}(Eu) \subseteq V$;
3. $\|Eu\|_{W^{1,p}(\mathbb{R}^n)} \le C \|u\|_{W^{1,p}(U)}$.

The reflection used here is first order. Extending $W^{k,p}(U)$ on $C^k$ domains needs a higher-order reflection across the flattened boundary charts, one that matches derivatives through order $k - 1$, with Babich–Hestenes–Seeley reflection coefficients.

## Depends on

- [Sobolev class `W^{k,p}(U)`](../sobolev-classes-on-space-time-cylinders/mem-sobolev-on.md)
- [Sobolev norm `‖f‖_{W^{k,p}(U)}`](../sobolev-classes-on-space-time-cylinders/sobolev-norm.md)
- [Sobolev space $W^{k,p}(\mathbb{R}^n)$](../sobolev-embedding-theorem/mem-sobolev-wk.md)
- [C^k and C^{k,α} boundary regularity of open sets in ℝⁿ](ck-and-holder-boundary-regularity-on-rn.md)

## Proof depends on

- [Global approximation by functions smooth up to the boundary on C¹ domains](global-smooth-approximation-up-to-boundary.md)
- [Smooth partitions of unity subordinate to a finite open cover](../../distributions/test-function-partition-of-unity.md)

## Sources

- [L. C. Evans, *Partial Differential Equations*, 2nd ed., AMS, 2010](https://doi.org/10.1090/gsm/019), Section 5.4, Theorem 1 (Extension theorem), pp. 268–271.
- [H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*, Springer, 2011](https://doi.org/10.1007/978-0-387-70914-7), Section 9.2, Theorem 9.7, pp. 272–275.
