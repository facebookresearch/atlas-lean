# The tautological ring $R^*(\overline{\mathcal{M}}_{g,n})$

The system of tautological rings $\{R^*(\overline{\mathcal{M}}_{g,n}) \subseteq A^*(\overline{\mathcal{M}}_{g,n}, \mathbb{Q})\}_{2g-2+n>0}$ is the smallest collection of $\mathbb{Q}$-subalgebras containing $1$ that is closed under pushforward along all forgetful morphisms and all boundary clutching morphisms.

More explicitly, the system $\{R^*(\overline{\mathcal{M}}_{g,n})\}$ is uniquely characterized by the following closure properties for all $g, n \ge 0$ with $2g - 2 + n > 0$:

1. $R^*(\overline{\mathcal{M}}_{g,n})$ is a graded unital $\mathbb{Q}$-subalgebra of $A^*(\overline{\mathcal{M}}_{g,n}, \mathbb{Q})$;
2. for every forgetful morphism $\pi \colon \overline{\mathcal{M}}_{g,n+1} \to \overline{\mathcal{M}}_{g,n}$, $\pi_*(R^*(\overline{\mathcal{M}}_{g,n+1})) \subseteq R^*(\overline{\mathcal{M}}_{g,n})$;
3. for every non-separating clutching $\xi_{\mathrm{irr}} \colon \overline{\mathcal{M}}_{g-1,n+2} \to \overline{\mathcal{M}}_{g,n}$ ($g \ge 1$), $(\xi_{\mathrm{irr}})_*(R^*(\overline{\mathcal{M}}_{g-1,n+2})) \subseteq R^*(\overline{\mathcal{M}}_{g,n})$;
4. for every separating clutching $\xi_{h,S} \colon \overline{\mathcal{M}}_{h,|S|+1} \times \overline{\mathcal{M}}_{g-h,|S^c|+1} \to \overline{\mathcal{M}}_{g,n}$ and all $\alpha \in R^*(\overline{\mathcal{M}}_{h,|S|+1})$, $\beta \in R^*(\overline{\mathcal{M}}_{g-h,|S^c|+1})$, $(\xi_{h,S})_*(\alpha \times \beta) \in R^*(\overline{\mathcal{M}}_{g,n})$.

The cohomological tautological ring $RH^*(\overline{\mathcal{M}}_{g,n}) \subseteq H^{2*}(\overline{\mathcal{M}}_{g,n}, \mathbb{Q})$ is the image of $R^*(\overline{\mathcal{M}}_{g,n})$ under the cycle class map, and the tautological ring $R^*(\mathcal{M}_{g,n})$ of the open moduli space is the image of $R^*(\overline{\mathcal{M}}_{g,n})$ under restriction to $\mathcal{M}_{g,n}$.

## Depends on

- [Universal curve isomorphism and forgetful morphism $\pi \colon \overline{\mathcal{M}}_{g,n+1} \to \overline{\mathcal{M}}_{g,n}$](../stable-curves-and-deligne-mumford/universal-curve-and-forgetful-morphism.md)
- [Boundary clutching morphisms on $\overline{\mathcal{M}}_{g,n}$](../stable-curves-and-deligne-mumford/boundary-clutching-morphisms.md)
- [Rational Chow Group](../../../../algebraic-stacks/chow-groups-of-stacks-and-intrinsic-normal-cones/stack-chow-groups/rational-chow-group.md)

## Proof depends on

- [Universal curve isomorphism and forgetful morphism $\pi \colon \overline{\mathcal{M}}_{g,n+1} \to \overline{\mathcal{M}}_{g,n}$](../stable-curves-and-deligne-mumford/universal-curve-and-forgetful-morphism.md)
- [Boundary clutching morphisms on $\overline{\mathcal{M}}_{g,n}$](../stable-curves-and-deligne-mumford/boundary-clutching-morphisms.md)
- [Rational Chow Group](../../../../algebraic-stacks/chow-groups-of-stacks-and-intrinsic-normal-cones/stack-chow-groups/rational-chow-group.md)

## Sources

- C. Faber and R. Pandharipande, *Relative maps and tautological classes*, J. Eur. Math. Soc. 7 (2005), §0.1, pp. 13–15, [https://doi.org/10.4171/JEMS/20](https://doi.org/10.4171/JEMS/20).
- R. Vakil, *The moduli space of curves and its tautological ring*, Notices Amer. Math. Soc. 50 (2003), no. 6, pp. 647–658, [https://www.ams.org/notices/200306/fea-vakil.pdf](https://www.ams.org/notices/200306/fea-vakil.pdf).
- R. Pandharipande, *A calculus for the moduli space of curves*, in *Algebraic Geometry: Salt Lake City 2015*, Proc. Sympos. Pure Math. 97.1, AMS, 2018, §1, pp. 459–488, [https://doi.org/10.1090/pspum/097.1/01682](https://doi.org/10.1090/pspum/097.1/01682).
