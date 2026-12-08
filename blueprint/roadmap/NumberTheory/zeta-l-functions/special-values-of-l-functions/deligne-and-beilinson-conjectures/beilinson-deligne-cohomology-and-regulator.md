# Real Deligne–Beilinson cohomology and the Beilinson regulator

For a smooth projective variety $X$ over $\mathbb{Q}$, real Deligne–Beilinson cohomology $H^i_{\mathcal{D}}(X_{/\mathbb{R}}, \mathbb{R}(j))$ is the hypercohomology of the real Deligne complex, and the Beilinson regulator maps integral motivic cohomology $H^i_{\mathcal{M}}(X, \mathbb{Q}(j))_{\mathbb{Z}}$ into it via higher Chern classes.

**Definition (Real Deligne–Beilinson cohomology and Beilinson regulator).** Let $X$ be a smooth projective variety over $\mathbb{Q}$, and let $X(\mathbb{C})$ carry the anti-holomorphic involution $F_\infty$ induced by complex conjugation. For any integer $j \in \mathbb{Z}$, set $\mathbb{R}(j) = (2\pi i)^j \mathbb{R} \subset \mathbb{C}$, and define the **Deligne complex** $\mathbb{R}(j)_{\mathcal{D}}$ on $X(\mathbb{C})$ as the complex of sheaves

$$
\mathbb{R}(j)_{\mathcal{D}} \;:\; 0 \longrightarrow \mathbb{R}(j) \longrightarrow \mathcal{O}_{X(\mathbb{C})} \xrightarrow{\;d\;} \Omega^1_{X(\mathbb{C})} \xrightarrow{\;d\;} \cdots \xrightarrow{\;d\;} \Omega^{j-1}_{X(\mathbb{C})} \longrightarrow 0
$$

placed in degrees $0, 1, \dots, j$ (for $j \le 0$, simply $\mathbb{R}(j)$ in degree $0$). The **real Deligne–Beilinson cohomology** is the $F_\infty$-invariant hypercohomology

$$
H^i_{\mathcal{D}}(X_{/\mathbb{R}}, \mathbb{R}(j)) := \mathbb{H}^i\bigl(X(\mathbb{C}),\, \mathbb{R}(j)_{\mathcal{D}}\bigr)^+,
$$

where $F_\infty$ acts simultaneously on $X(\mathbb{C})$ and on the coefficients $\mathbb{R}(j)$ via complex conjugation. For $i < 2j$, there is a canonical short exact sequence

$$
0 \longrightarrow F^j H^{i-1}_{\mathrm{dR}}(X_{/\mathbb{R}}) \longrightarrow H^{i-1}_B(X(\mathbb{C}), \mathbb{R}(j-1))^+ \longrightarrow H^i_{\mathcal{D}}(X_{/\mathbb{R}}, \mathbb{R}(j)) \longrightarrow 0,
$$

identifying $H^i_{\mathcal{D}}(X_{/\mathbb{R}}, \mathbb{R}(j))$ with $H^{i-1}_B(X(\mathbb{C}), \mathbb{R}(j-1))^+ / F^j H^{i-1}_{\mathrm{dR}}(X_{/\mathbb{R}})$. Let $H^i_{\mathcal{M}}(X, \mathbb{Q}(j)) = \operatorname{Gr}^j_\gamma K_{2j-i}(X) \otimes \mathbb{Q}$ be rational motivic cohomology, and let $H^i_{\mathcal{M}}(X, \mathbb{Q}(j))_{\mathbb{Z}}$ denote the integral subspace (the image of $K_{2j-i}(\mathcal{X})^{(j)} \otimes \mathbb{Q}$ for a regular proper flat model $\mathcal{X}/\mathbb{Z}$, independent of the model when one exists). The **Beilinson regulator map** is the higher Chern character

$$
r_{\mathcal{D}} \colon H^i_{\mathcal{M}}(X, \mathbb{Q}(j))_{\mathbb{Z}} \longrightarrow H^i_{\mathcal{D}}(X_{/\mathbb{R}}, \mathbb{R}(j)).
$$

## Depends on

- [Borel regulator map and higher regulators](../dirichlet-and-borel-regulators/borel-regulator-map.md)
- [Deligne periods of a pure motive](deligne-periods-of-a-motive.md)

## Proof depends on

- [Borel regulator map and higher regulators](../dirichlet-and-borel-regulators/borel-regulator-map.md)

## Sources

- Alexander A. Beilinson, *Higher regulators and values of $L$-functions*, Journal of Soviet Mathematics 30 (1985), 2036–2070 (Russian original: *Itogi Nauki i Tekhniki* 24, 1984), §1–§2, <https://doi.org/10.1007/BF02105861>.
- Michael Rapoport, Norbert Schappacher, and Peter Schneider (eds.), *Beilinson's Conjectures on Special Values of $L$-Functions*, Perspectives in Mathematics 4, Academic Press, 1988, Chapters 1–4, <https://www.sciencedirect.com/book/9780125811200/beilinsons-conjectures-on-special-values-of-l-functions>.
- José Ignacio Burgos Gil, *The Regulators of Beilinson and Borel*, CRM Monograph Series 15, American Mathematical Society, 2002, Chapter 9, <https://doi.org/10.1090/crmm/015>.
