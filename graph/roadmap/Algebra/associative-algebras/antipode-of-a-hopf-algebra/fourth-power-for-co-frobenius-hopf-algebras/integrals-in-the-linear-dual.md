# The co-Frobenius condition in terms of integrals in the dual

Let $H$ be a Hopf algebra over a field $k$, with coproduct $\Delta(h)=\sum h_1\otimes h_2$, counit $\varepsilon$ and antipode $S$. Put $H^*=\operatorname{Hom}_k(H,k)$, the full linear dual. A functional $\lambda\in H^*$ is a **left integral** if for every $h\in H$,

$$
\sum h_1\lambda(h_2)=\lambda(h)1.
$$

A functional $\Lambda\in H^*$ is a **right integral** if for every $h\in H$,

$$
\sum\Lambda(h_1)h_2=\Lambda(h)1.
$$

Call $H$ **co-Frobenius** when it has a nonzero left integral in $H^*$. This convention imposes no finite-dimensionality or commutativity assumption on $H$.

## Depends on

- [Field](../../../rings-and-fields/field.md)
- [Linear map](../../../modules/linear-map.md), for the functionals in the dual.
- The Hopf algebra structure (`HopfAlgebra`), in particular its coproduct and unit.

## Proof depends on

None; this is a definition.

## Related results

- [Left integrals on a finite free Hopf algebra](../../exists-left-integral-sum-apply-mul-eq-co.md), for a result with finiteness and commutativity hypotheses.

## Sources

- Margaret Beattie, Daniel Bulacu and Blas Torrecillas, [*Radford’s $S^4$ formula for co-Frobenius Hopf algebras*](https://arxiv.org/pdf/math/0511535v2), arXiv:math/0511535v2 (2 June 2006), §1.1, pp. 2–3, especially the definitions immediately before (1.7).
- The [arXiv listing](https://arxiv.org/abs/math/0511535) states that the paper was accepted for publication in the *Journal of Algebra* (v2 dated 2 June 2006; listing read 19 December 2026). Journal edition: [*Journal of Algebra* **307** (2007), no. 1, 330–342](https://doi.org/10.1016/j.jalgebra.2006.06.004), Zbl 1115.16016 (not read; unverified).
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [`HopfAlgebra`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/HopfAlgebra/Basic.lean#L63-L70 "HopfAlgebra").
