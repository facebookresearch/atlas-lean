# Failure of Deligne–Mumford representability without $2g - 2 + n > 0$

Dropping the stability condition $2g - 2 + n > 0$ produces smooth $n$-marked curves with positive-dimensional automorphism group schemes, so the corresponding moduli stack $\mathcal{M}_{g,n}$ fails to have an unramified diagonal and is not a Deligne–Mumford stack.

Over any algebraically closed field $k$, there are exactly four non-negative integer pairs $(g, n)$ with $2g - 2 + n \le 0$:

- $(g, n) = (0, 0)$: $C \cong \mathbb{P}^1_k$ has $\underline{\operatorname{Aut}}_k(\mathbb{P}^1) \cong \operatorname{PGL}_{2,k}$ of dimension $3$, so $\mathcal{M}_{0,0} \cong B\operatorname{PGL}_2$ has stack dimension $-3$;
- $(g, n) = (0, 1)$: $(\mathbb{P}^1_k; \infty)$ has $\underline{\operatorname{Aut}}_k(\mathbb{P}^1; \infty) \cong \mathbb{G}_{a,k} \rtimes \mathbb{G}_{m,k}$ of dimension $2$, giving stack dimension $-2$;
- $(g, n) = (0, 2)$: $(\mathbb{P}^1_k; 0, \infty)$ has $\underline{\operatorname{Aut}}_k(\mathbb{P}^1; 0, \infty) \cong \mathbb{G}_{m,k}$ of dimension $1$ (scaling $z \mapsto \lambda z$ for $\lambda \in k^\times$), giving stack dimension $-1$;
- $(g, n) = (1, 0)$: any smooth genus-$1$ curve $E$ over $k$ admits a simply transitive translation action of its Jacobian $E$ itself, so the identity component $\underline{\operatorname{Aut}}^0_k(E) \cong E$ has dimension $1$ (while the $j$-line provides $1$ modulus, yielding stack dimension $1 - 1 = 0 = 3g - 3 + n$).

In every one of these four cases, the automorphism group scheme of a geometric point has strictly positive dimension, so the diagonal morphism $\Delta \colon \mathcal{M}_{g,n} \to \mathcal{M}_{g,n} \times_k \mathcal{M}_{g,n}$ is not unramified (nor finite). Since every Deligne–Mumford stack has unramified diagonal (and every separated Deligne–Mumford stack has finite inertia), $\mathcal{M}_{g,n}$ is strictly an Artin stack of dimension $3g - 3 + n$ rather than a Deligne–Mumford stack. Likewise, allowing unstable rational components ($g_v = 0, n_v \le 2$) inside nodal curves with $2g - 2 + n > 0$ yields an unbounded Artin stack of prestable curves with positive-dimensional stabilizers and non-separated limits.

## Depends on

- [Prestable and stable $n$-marked nodal curves](prestable-and-stable-marked-curve.md)
- [Is Deligne Mumford Stack](../../../../algebraic-stacks/fppf-stacks-atlases-and-small-sites/general-stack-geometry/is-deligne-mumford-stack.md)

## Proof depends on

- [Prestable and stable $n$-marked nodal curves](prestable-and-stable-marked-curve.md)
- [Finite automorphism and ampleness criterion for stable curves](finite-automorphism-criterion-for-stable-curves.md)
- [Is Deligne Mumford Stack](../../../../algebraic-stacks/fppf-stacks-atlases-and-small-sites/general-stack-geometry/is-deligne-mumford-stack.md)

## Sources

- P. Deligne and D. Mumford, *The irreducibility of the space of curves of given genus*, Publ. Math. IHÉS 36 (1969), §1, pp. 75–78, [https://doi.org/10.1007/BF02684599](https://doi.org/10.1007/BF02684599).
- J. Harris and I. Morrison, *Moduli of Curves*, Graduate Texts in Mathematics 187, Springer, 1998, Chapter 2, §2B, pp. 42–48, [https://doi.org/10.1007/b98867](https://doi.org/10.1007/b98867).
- M. Olsson, *Algebraic Spaces and Stacks*, AMS Colloquium Publications 62, AMS, 2016, Chapter 8, Theorem 8.3.3, pp. 180–183, [https://doi.org/10.1090/coll/062](https://doi.org/10.1090/coll/062).
