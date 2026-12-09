# Seidel's homological mirror symmetry for the quartic K3 surface

For the smooth symplectic quartic K3 surface $X_4 \subset \mathbb C\mathbb P^3$, Seidel's theorem constructs a mirror-map reparametrization and a $\mathbb Z$-graded triangulated equivalence between the split-closed derived Fukaya category $D^\pi \mathcal F(X_4)$ and $D^b \operatorname{Coh}(Z_q^*)$ of the mirror quartic family over the Novikov field.

Let $X_4 \subset \mathbb C\mathbb P^3$ be a smooth quartic surface (a Calabi–Yau $2$-fold, K3 surface) equipped with the restriction of the Fubini–Study symplectic form, and let $\Lambda_{\mathbb Q}$ be the Novikov field over $\mathbb Q$ (with integer subring $\Lambda_{\mathbb N} = \mathbb Q[[q]]$). Let $Z_q^*$ be the mirror quartic K3 surface over $\Lambda_{\mathbb Q}$, defined as the unique minimal resolution of the orbifold quotient of the quartic hypersurface $\{y_0 y_1 y_2 y_3 + q(y_0^4 + y_1^4 + y_2^4 + y_3^4) = 0\} \subset \mathbb P^3_{\Lambda_{\mathbb Q}}$ by the group $\Gamma_{16} = \{[\operatorname{diag}(\alpha_0, \alpha_1, \alpha_2, \alpha_3)] : \alpha_k^4 = 1,\; \alpha_0\alpha_1\alpha_2\alpha_3 = 1\} \cong \mathbb Z/4 \times \mathbb Z/4$.

**Theorem (Seidel 2015):** There exists a formal mirror-map automorphism $\psi \in \operatorname{End}(\Lambda_{\mathbb N})^\times$ (with lift $\hat\psi$ to $\Lambda_{\mathbb Q}$) and an equivalence of $\mathbb Z$-graded triangulated categories over $\Lambda_{\mathbb Q}$:

$$
D^\pi \mathcal F(X_4) \xrightarrow{\;\sim\;} \hat\psi^* D^b \operatorname{Coh}(Z_q^*).
$$

## Depends on

- [Relative Fukaya category and first-order Hochschild deformation](relative-fukaya-category-and-first-order-deformation.md)
- [Formal $A_\infty$-deformations and Hochschild obstruction theory](../hochschild-calculus-and-calabi-yau-structures/deformations-and-hochschild-obstruction-theory-of-a-infinity-algebras.md)
- [Seidel's long exact triangle for Lagrangian Dehn twists](../exact-and-wrapped-fukaya-categories/seidel-long-exact-triangle-for-lagrangian-dehn-twists.md)
- [Quasi-equivalence invariance of $D^\pi(\mathcal A)$ and split-generation](../a-infinity-structures-and-homological-perturbation/quasi-equivalence-invariance-and-split-generation.md)

## Proof depends on

- [Relative Fukaya category and first-order Hochschild deformation](relative-fukaya-category-and-first-order-deformation.md)
- [Formal $A_\infty$-deformations and Hochschild obstruction theory](../hochschild-calculus-and-calabi-yau-structures/deformations-and-hochschild-obstruction-theory-of-a-infinity-algebras.md)
- [Seidel's long exact triangle for Lagrangian Dehn twists](../exact-and-wrapped-fukaya-categories/seidel-long-exact-triangle-for-lagrangian-dehn-twists.md)

## Expansion

Decomposing Seidel's quartic K3 HMS theorem into intermediate results requires:

- **Affine quartic $M = X_4 \setminus D$ and vanishing-cycle Lagrangian spheres:** constructing a distinguished configuration of $64$ (or $16$ / $\Gamma$-equivariant) exact Lagrangian $2$-spheres in the affine quartic complement via Lefschetz fibrations and matching cycles;
- **Algebraic classification of $Q_4$ and $Q_{64}$ (Seidel §3–5 and §10):** computing the twisted Hochschild cohomology $HH^2$ of the directed endomorphism algebra of the affine vanishing cycles and proving that all nontrivial first-order $A_\infty$-deformations are unique up to mirror-map reparametrization $\psi$;
- **First-order disk count crossing the hyperplane divisor $D$:** verifying that the order-$q^1$ relative Fukaya deformation class in $HH^2$ is nonzero by counting rigid degree-$1$ disks intersecting $D$ once;
- **Split-generation of $\mathcal F(X_4)$:** applying Seidel's Dehn twist exact triangles and monodromy negativity (Seidel §7–9) to prove that the vanishing spheres split-generate $D^\pi \mathcal F(X_4)$.

## Sources

- P. Seidel, *Homological mirror symmetry for the quartic surface*, Mem. Amer. Math. Soc. 236 (2015), no. 1116, Theorem 1.1, [doi:10.1090/memo/1116](https://doi.org/10.1090/memo/1116).
