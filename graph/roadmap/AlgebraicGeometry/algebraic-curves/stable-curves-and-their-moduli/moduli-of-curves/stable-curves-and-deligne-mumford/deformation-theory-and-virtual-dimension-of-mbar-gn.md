# Deformation theory and dimension $3g - 3 + n$ of $\overline{\mathcal{M}}_{g,n}$

For a stable $n$-marked curve $(C; p_1, \dots, p_n)$ of arithmetic genus $g$ over an algebraically closed field $k$ ($2g - 2 + n > 0$), first-order deformations are classified by $\operatorname{Ext}^1_{\mathcal{O}_C}(\Omega^1_C(\sum p_i), \mathcal{O}_C)$ of dimension $3g - 3 + n$ and obstructions vanish.

Let $D = \sum_{i=1}^n p_i$ be the reduced divisor of marked points and let $\Omega^1_C(D)$ be the sheaf of Kähler differentials twisted by $D$. The global $\operatorname{Ext}$ groups $\operatorname{Ext}^j_{\mathcal{O}_C}(\Omega^1_C(D), \mathcal{O}_C)$ govern infinitesimal automorphisms ($j = 0$), first-order deformations ($j = 1$), and obstructions ($j = 2$):

1. $\operatorname{Ext}^0_{\mathcal{O}_C}(\Omega^1_C(D), \mathcal{O}_C) = 0$ (no nonzero infinitesimal automorphisms) and $\operatorname{Ext}^2_{\mathcal{O}_C}(\Omega^1_C(D), \mathcal{O}_C) = 0$ (unobstructed deformations);
2. by Serre duality on the Gorenstein curve $C$, $\operatorname{Ext}^1_{\mathcal{O}_C}(\Omega^1_C(D), \mathcal{O}_C) \cong H^0(C, \Omega^1_C(D) \otimes \omega_C)^\vee$, and Riemann–Roch gives the exact (and virtual) dimension

$$\dim_k \operatorname{Ext}^1_{\mathcal{O}_C}\!\left(\Omega^1_C(D), \mathcal{O}_C\right) = 3g - 3 + n;$$

3. the local-to-global $\operatorname{Ext}$ spectral sequence yields a short exact sequence

$$0 \to H^1\!\left(C, \mathcal{H}om_{\mathcal{O}_C}(\Omega^1_C(D), \mathcal{O}_C)\right) \to \operatorname{Ext}^1_{\mathcal{O}_C}(\Omega^1_C(D), \mathcal{O}_C) \to \bigoplus_{q \in \operatorname{Sing}(C)} \operatorname{Ext}^1_{\mathcal{O}_{C,q}}(\Omega^1_{C,q}, \mathcal{O}_{C,q}) \to 0,$$

where each node $q$ contributes a $1$-dimensional smoothing space $T_q' \otimes T_q''$ (tensor product of the tangent lines to the two branches at $q$). Consequently, the miniversal deformation ring over $W(k)$ (or $k$) is a formal power series ring $W(k)\llbracket t_1, \dots, t_{3g-3+n}\rrbracket$, with the loci where individual nodes persist cut out by independent coordinate hyperplanes $t_e = 0$.

## Depends on

- [Prestable and stable $n$-marked nodal curves](prestable-and-stable-marked-curve.md)

## Proof depends on

- [Prestable and stable $n$-marked nodal curves](prestable-and-stable-marked-curve.md)
- [Finite automorphism and ampleness criterion for stable curves](finite-automorphism-criterion-for-stable-curves.md)
- [Riemann's equality in large degree, from Riemann–Roch](../../../divisors-line-bundles-and-cohomology-of-curves/divisors-on-curves/lpolynomial/ell-eq-degree-add-one-sub-genus-ff-of-ri.md)

## Sources

- P. Deligne and D. Mumford, *The irreducibility of the space of curves of given genus*, Publ. Math. IHÉS 36 (1969), §1, Proposition 1.5, pp. 80–83, [https://doi.org/10.1007/BF02684599](https://doi.org/10.1007/BF02684599).
- E. Arbarello, M. Cornalba, and P. A. Griffiths, *Geometry of Algebraic Curves, Volume II*, Springer, 2011, Chapter XI, §3–§6, pp. 176–201, [https://doi.org/10.1007/978-3-540-69392-5](https://doi.org/10.1007/978-3-540-69392-5).
- J. Harris and I. Morrison, *Moduli of Curves*, Springer, 1998, Chapter 3, §3B, pp. 93–101, [https://doi.org/10.1007/b98867](https://doi.org/10.1007/b98867).
