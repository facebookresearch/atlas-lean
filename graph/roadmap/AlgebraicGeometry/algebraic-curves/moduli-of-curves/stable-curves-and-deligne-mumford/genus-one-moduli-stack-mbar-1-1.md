# Structure and generic $\mathbb{Z}/2$ stabilizer of $\overline{\mathcal{M}}_{1,1}$

Over $\mathbb{Z}[1/6]$ (and in particular over $\mathbb{C}$), the moduli stack $\overline{\mathcal{M}}_{1,1}$ is isomorphic to the weighted projective stack $\mathcal{P}(4, 6) = [(\mathbb{A}^2 \setminus \{0\}) / \mathbb{G}_m]$ with generic stabilizer $\mathbb{Z}/2$, coarse moduli space $\mathbb{P}^1_j$, and boundary point $[\Delta_{\mathrm{irr}}]$ of stack degree $1/2$.

Every $1$-pointed stable curve of genus $1$ over a field $k$ of characteristic $\ne 2, 3$ is presented by a short Weierstrass equation $y^2 = x^3 + g_2 x + g_3$ with $(g_2, g_3) \ne (0, 0)$ (smooth when $\Delta = -16(4g_2^3 + 27g_3^2) \ne 0$, nodal rational when $\Delta = 0$) and marked point at infinity, unique up to $(x, y) \mapsto (\lambda^2 x, \lambda^3 y)$ scaling $(g_2, g_3) \mapsto (\lambda^4 g_2, \lambda^6 g_3)$. Consequently:

1. $\overline{\mathcal{M}}_{1,1} \cong [(\mathbb{A}^2 \setminus \{0\}) / \mathbb{G}_m] = \mathcal{P}(4, 6)$ over $\mathbb{Z}[1/6]$, with coarse moduli space $\overline{M}_{1,1} \cong \mathbb{P}^1_j$ via the $j$-invariant $j = 1728 \cdot 4g_2^3 / (4g_2^3 + 27g_3^2)$;
2. every point $(E, p)$ carries the elliptic involution $x \mapsto x, y \mapsto -y$ ($\lambda = -1$), giving a generic automorphism group $\mathbb{Z}/2$, enlarged to $\mathbb{Z}/4$ at $j = 1728$ ($g_3 = 0$) and $\mathbb{Z}/6$ at $j = 0$ ($g_2 = 0$);
3. the unique boundary point $\Delta_{\mathrm{irr}}$ (a rational curve with one node and one smooth marking) has automorphism group $\mathbb{Z}/2$ exchanging the two branches at the node, so its stack degree in $A_0(\overline{\mathcal{M}}_{1,1}, \mathbb{Q})$ is $\deg([\Delta_{\mathrm{irr}}]) = \frac{1}{2}$;
4. the Hodge line bundle $\mathbb{E} = \pi_* \omega_\pi$ and the cotangent line bundle $\mathbb{L}_1 = \sigma_1^* \omega_\pi$ are both isomorphic to $\mathcal{O}_{\mathcal{P}(4,6)}(1)$, while the discriminant $\Delta$ is a section of $\mathcal{O}_{\mathcal{P}(4,6)}(12)$ vanishing to order $1$ at $\Delta_{\mathrm{irr}}$, giving $\mathbb{E}^{\otimes 12} \cong \mathcal{O}(\Delta_{\mathrm{irr}})$ and $\deg(\mathbb{E}) = \deg(\mathbb{L}_1) = \frac{1}{24}$.

## Depends on

- [Deligne–Mumford–Knudsen compactification $\overline{\mathcal{M}}_{g,n}$](deligne-mumford-stack-of-stable-curves.md)
- [The Hodge bundle $\mathbb{E}$ on $\overline{\mathcal{M}}_{g,n}$](hodge-bundle-on-mbar-gn.md)
- [Cotangent line bundles $\mathbb{L}_i$ on $\overline{\mathcal{M}}_{g,n}$](cotangent-line-bundles-on-mbar-gn.md)

## Proof depends on

- [Deligne–Mumford–Knudsen compactification $\overline{\mathcal{M}}_{g,n}$](deligne-mumford-stack-of-stable-curves.md)
- [Normal-crossings boundary divisor and dual-graph stratification](normal-crossings-boundary-stratification.md)
- [The Hodge bundle $\mathbb{E}$ on $\overline{\mathcal{M}}_{g,n}$](hodge-bundle-on-mbar-gn.md)
- [Cotangent line bundles $\mathbb{L}_i$ on $\overline{\mathcal{M}}_{g,n}$](cotangent-line-bundles-on-mbar-gn.md)

## Sources

- P. Deligne and M. Rapoport, *Les schémas de modules de courbes elliptiques*, in *Modular Functions of One Variable II*, Lecture Notes in Mathematics 349, Springer, 1973, Chapter VI, §1, pp. 276–282, [https://doi.org/10.1007/978-3-540-37855-6_4](https://doi.org/10.1007/978-3-540-37855-6_4).
- W. Fulton and M. Olsson, *The Picard group of $\mathcal{M}_{1,1}$*, Algebra Number Theory 4 (2010), §2–§3, pp. 87–104, [https://doi.org/10.2140/ant.2010.4.87](https://doi.org/10.2140/ant.2010.4.87).
- R. Hain, *Lectures on moduli spaces of elliptic curves*, in *Transformation Groups and Moduli Spaces of Curves*, ALM 16, International Press, 2011, §5–§7, pp. 113–128.
