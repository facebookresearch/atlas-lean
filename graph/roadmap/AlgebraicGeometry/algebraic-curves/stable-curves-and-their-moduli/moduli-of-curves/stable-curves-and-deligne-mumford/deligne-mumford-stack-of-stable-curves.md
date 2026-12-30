# Deligne–Mumford–Knudsen compactification $\overline{\mathcal{M}}_{g,n}$

For all integers $g, n \ge 0$ with $2g - 2 + n > 0$, the moduli stack $\overline{\mathcal{M}}_{g,n}$ of stable $n$-marked curves of genus $g$ is a smooth, proper, geometrically irreducible Deligne–Mumford stack over $\operatorname{Spec} \mathbb{Z}$ of relative dimension $3g - 3 + n$.

Let $\overline{\mathcal{M}}_{g,n}$ be the fibred category over $(\mathrm{Sch}/\mathbb{Z})_{\mathrm{fppf}}$ whose fibre over a scheme $S$ is the groupoid of families $(\pi \colon \mathcal{C} \to S; \sigma_1, \dots, \sigma_n)$ of stable $n$-marked curves of genus $g$. Then:

1. $\overline{\mathcal{M}}_{g,n}$ is a Deligne–Mumford stack of finite type over $\operatorname{Spec} \mathbb{Z}$, obtained locally as a quotient of a locally closed subscheme of a Hilbert scheme of tri-canonically embedded curves by $\operatorname{PGL}_N$;
2. $\overline{\mathcal{M}}_{g,n} \to \operatorname{Spec} \mathbb{Z}$ is smooth of pure relative dimension $3g - 3 + n$;
3. $\overline{\mathcal{M}}_{g,n} \to \operatorname{Spec} \mathbb{Z}$ is proper (separated and universally closed), established via the stable reduction theorem for curves over discrete valuation rings;
4. the open substack $\mathcal{M}_{g,n} \subset \overline{\mathcal{M}}_{g,n}$ parametrizing smooth $n$-marked curves is dense in every fibre over $\operatorname{Spec} \mathbb{Z}$, and every geometric fibre $\overline{\mathcal{M}}_{g,n} \otimes \bar{k}$ is irreducible.

## Depends on

- [Prestable and stable $n$-marked nodal curves](prestable-and-stable-marked-curve.md)
- [Is Deligne Mumford Stack](../../../../algebraic-stacks/fppf-stacks-atlases-and-small-sites/general-stack-geometry/is-deligne-mumford-stack.md)
- [Stable Curve Stack Model](../../stable-curve-stack-models/stable-curve-stack-model.md)
- [Has Dimension](../../stable-curve-stack-models/has-dimension.md)

## Proof depends on

- [A morphism of schemes is finite if and only if it is proper and affine](../../../../schemes-and-morphisms/immersions-proper-and-quasi-finite-morphisms/proper-and-universally-closed-morphisms/finite-iff-proper-and-affine.md)
- [Prestable and stable $n$-marked nodal curves](prestable-and-stable-marked-curve.md)
- [Finite automorphism and ampleness criterion for stable curves](finite-automorphism-criterion-for-stable-curves.md)
- [Deformation theory and dimension $3g - 3 + n$ of $\overline{\mathcal{M}}_{g,n}$](deformation-theory-and-virtual-dimension-of-mbar-gn.md)
- [Is Deligne Mumford Stack](../../../../algebraic-stacks/fppf-stacks-atlases-and-small-sites/general-stack-geometry/is-deligne-mumford-stack.md)
- [Stable Curve Stack Model](../../stable-curve-stack-models/stable-curve-stack-model.md)
- [Has Dimension](../../stable-curve-stack-models/has-dimension.md)

## Expansion

This node is a high-level umbrella theorem still to be broken down into dedicated sub-results:

- Hilbert-scheme presentation of tri-canonically embedded $n$-marked stable curves using $\omega_C(\sum p_i)^{\otimes 3}$ and proof that the resulting $\operatorname{PGL}_N$-quotient is a Deligne–Mumford stack (Deligne–Mumford 1969, Theorem 5.2; Knudsen 1983, Theorem 2.7);
- representability and finiteness of the $\operatorname{Isom}$-scheme $\underline{\operatorname{Isom}}_S(C_1, C_2)$ proving separatedness of $\overline{\mathcal{M}}_{g,n}$ (Deligne–Mumford 1969, Theorem 1.11);
- the stable reduction theorem over discrete valuation rings proving properness of $\overline{\mathcal{M}}_{g,n}$ (Deligne–Mumford 1969, Corollary 2.7; Artin–Winters 1971);
- connectedness and irreducibility of geometric fibres in characteristic $0$ (via Hurwitz spaces or Teichmüller theory) and positive characteristic (via specialization over $\operatorname{Spec} \mathbb{Z}$; Deligne–Mumford 1969, §5; Fulton 1969).

## Sources

- P. Deligne and D. Mumford, *The irreducibility of the space of curves of given genus*, Publ. Math. IHÉS 36 (1969), Theorem 5.2, pp. 106–109, [https://doi.org/10.1007/BF02684599](https://doi.org/10.1007/BF02684599).
- F. F. Knudsen, *The projectivity of the moduli space of stable curves, II: The stacks $M_{g,n}$*, Math. Scand. 52 (1983), Theorem 2.7, pp. 187–190, [https://doi.org/10.7146/math.scand.a-12001](https://doi.org/10.7146/math.scand.a-12001).
- E. Arbarello, M. Cornalba, and P. A. Griffiths, *Geometry of Algebraic Curves, Volume II*, Springer, 2011, Chapter XII, §4–§8, pp. 262–294, [https://doi.org/10.1007/978-3-540-69392-5](https://doi.org/10.1007/978-3-540-69392-5).
