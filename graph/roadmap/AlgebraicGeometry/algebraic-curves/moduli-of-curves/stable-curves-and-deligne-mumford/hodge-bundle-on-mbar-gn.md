# The Hodge bundle $\mathbb{E}$ on $\overline{\mathcal{M}}_{g,n}$

For $2g - 2 + n > 0$, the Hodge bundle on $\overline{\mathcal{M}}_{g,n}$ is the locally free sheaf $\mathbb{E} = \mathbb{E}_{g,n} := \pi_* \omega_\pi$ of rank $g$, whose fibre over a stable curve $(C; p_1, \dots, p_n)$ is the $g$-dimensional space $H^0(C, \omega_C)$ of global sections of its dualizing sheaf.

Let $\pi \colon \overline{\mathcal{C}}_{g,n} \to \overline{\mathcal{M}}_{g,n}$ be the universal stable curve. On every geometric fibre $C$, Serre duality gives $h^1(C, \omega_C) = h^0(C, \mathcal{O}_C) = 1$ and $h^0(C, \omega_C) = h^1(C, \mathcal{O}_C) = g$. By cohomology and base change (Grauert's theorem on the smooth base $\overline{\mathcal{M}}_{g,n}$), $\mathbb{E} = \pi_* \omega_\pi$ is locally free of rank $g$ (rank $0$ when $g = 0$), $R^1 \pi_* \omega_\pi \cong \mathcal{O}_{\overline{\mathcal{M}}_{g,n}}$, and formation of $\mathbb{E}$ commutes with arbitrary base change.

The Hodge bundle obeys three canonical functorial compatibilities:

1. **Forgetful pullback**: under $\pi \colon \overline{\mathcal{M}}_{g,n+1} \to \overline{\mathcal{M}}_{g,n}$, $\pi^* \mathbb{E}_{g,n} \cong \mathbb{E}_{g,n+1}$;
2. **Separating clutching**: $\xi_{h,S}^* \mathbb{E}_{g,n} \cong \operatorname{pr}_1^* \mathbb{E}_{h, |S|+1} \oplus \operatorname{pr}_2^* \mathbb{E}_{g-h, |S^c|+1}$;
3. **Non-separating clutching** ($g \ge 1$): there is a canonical short exact sequence of vector bundles on $\overline{\mathcal{M}}_{g-1,n+2}$,

$$0 \longrightarrow \mathbb{E}_{g-1,n+2} \longrightarrow \xi_{\mathrm{irr}}^* \mathbb{E}_{g,n} \xrightarrow{\ \operatorname{Res}\ } \mathcal{O}_{\overline{\mathcal{M}}_{g-1,n+2}} \longrightarrow 0,$$

induced by taking the residue at one branch of the glued node.

## Depends on

- [Universal curve isomorphism and forgetful morphism $\pi \colon \overline{\mathcal{M}}_{g,n+1} \to \overline{\mathcal{M}}_{g,n}$](universal-curve-and-forgetful-morphism.md)
- [Relative dualizing sheaf on the universal stable curve](dualizing-sheaf-and-canonical-class-on-universal-curve.md)
- [Boundary clutching morphisms on $\overline{\mathcal{M}}_{g,n}$](boundary-clutching-morphisms.md)

## Proof depends on

- [Universal curve isomorphism and forgetful morphism $\pi \colon \overline{\mathcal{M}}_{g,n+1} \to \overline{\mathcal{M}}_{g,n}$](universal-curve-and-forgetful-morphism.md)
- [Relative dualizing sheaf on the universal stable curve](dualizing-sheaf-and-canonical-class-on-universal-curve.md)
- [Boundary clutching morphisms on $\overline{\mathcal{M}}_{g,n}$](boundary-clutching-morphisms.md)

## Sources

- D. Mumford, *Towards an enumerative geometry of the moduli space of curves*, in *Arithmetic and Geometry, Vol. II*, Progress in Mathematics 36, Birkhäuser, 1983, §5, pp. 295–302, [https://doi.org/10.1007/978-1-4757-9286-7_12](https://doi.org/10.1007/978-1-4757-9286-7_12).
- C. Faber and R. Pandharipande, *Hodge integrals and Gromov–Witten theory*, Invent. Math. 139 (2000), §1, pp. 175–177, [https://doi.org/10.1007/s002229900028](https://doi.org/10.1007/s002229900028).
- E. Arbarello, M. Cornalba, and P. A. Griffiths, *Geometry of Algebraic Curves, Volume II*, Springer, 2011, Chapter XIII, §4, pp. 375–380, [https://doi.org/10.1007/978-3-540-69392-5](https://doi.org/10.1007/978-3-540-69392-5).
