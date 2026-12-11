# Period map and Griffiths infinitesimal period relation

A polarized variation of Hodge structure over a connected complex manifold $S$ determines a locally liftable holomorphic period map $\Phi : S \to \Gamma \backslash D$ into an arithmetic quotient of the period domain whose differential lands in the horizontal subbundle $T_h D$.

Let $(\mathbb{V}_{\mathbb{Z}}, \mathcal{F}^\bullet, Q)$ be a polarized variation of integral Hodge structure of weight $k$ over a connected complex manifold $S$, with base point $s_0 \in S$ and reference polarized lattice $(H_{\mathbb{Z}}, Q) = (\mathbb{V}_{\mathbb{Z}, s_0}/\mathrm{tors}, Q_{s_0})$. Let $\rho : \pi_1(S, s_0) \to G_{\mathbb{Z}} = \operatorname{Aut}(H_{\mathbb{Z}}, Q)$ be the monodromy representation, let $\Gamma = \operatorname{im}(\rho) \subseteq G_{\mathbb{Z}}$, and let $\pi : \widetilde{S} \to S$ be the universal cover.

1. **Holomorphicity and local liftability.** Parallel transport along paths in $\widetilde{S}$ trivializes $\pi^* \mathbb{V}_{\mathbb{Z}} \cong H_{\mathbb{Z}}$ and maps the pulled-back Hodge filtration $\pi^* \mathcal{F}^\bullet$ to a $\pi_1(S, s_0)$-equivariant holomorphic map $\widetilde{\Phi} : \widetilde{S} \to D$. Because $G_{\mathbb{Z}}$ acts properly discontinuously on $D$ (as $V$ is compact and $G_{\mathbb{Z}}$ is discrete in $G_{\mathbb{R}}$), $\Gamma \backslash D$ is a normal complex analytic space and $\widetilde{\Phi}$ descends to a locally liftable holomorphic **period map**

$$\Phi : S \longrightarrow \Gamma \backslash D.$$

2. **Infinitesimal period relation.** Griffiths transversality $\nabla(\mathcal{F}^p) \subseteq \mathcal{F}^{p-1} \otimes \Omega^1_S$ is equivalent to the **horizontality** of $\widetilde{\Phi}$: for every $x \in \widetilde{S}$,

$$d\widetilde{\Phi}_x(T_{\widetilde{S}, x}) \subseteq T_{h, \widetilde{\Phi}(x)} D \subseteq T_{\widetilde{\Phi}(x)} D.$$

In the geometric case of a smooth projective family $f : \mathcal{X} \to S$, $d\widetilde{\Phi}_s$ factors through the Kodaira–Spencer map $T_{S, s} \to H^1(X_s, T_{X_s})$ followed by the natural contraction map $H^1(X_s, T_{X_s}) \to \bigoplus_p \operatorname{Hom}(H^{p, k-p}(X_s), H^{p-1, k-p+1}(X_s))$.

## Depends on

- [Polarized variation of Hodge structure](variation-of-hodge-structure.md)
- [Period domains and compact duals](period-domains-and-compact-duals.md)
- [Griffiths transversality for geometric variations of Hodge structure](griffiths-transversality-for-geometric-vhs.md)

## Proof depends on

- [Polarized variation of Hodge structure](variation-of-hodge-structure.md)
- [Period domains and compact duals](period-domains-and-compact-duals.md)
- [Griffiths transversality for geometric variations of Hodge structure](griffiths-transversality-for-geometric-vhs.md)

## Sources

- P. A. Griffiths, *Periods of integrals on algebraic manifolds, II (Local study of the period mapping)*, [Amer. J. Math. 90 (1968), 805–865](https://doi.org/10.2307/2373485), §1–§2.
- C. Voisin, [*Hodge Theory and Complex Algebraic Geometry, I*](https://doi.org/10.1017/CBO9780511615344), Cambridge Studies in Advanced Mathematics 76, Cambridge University Press, 2002, §10.1–§10.2, Theorem 10.9 and §10.2.2.
- J. Carlson, S. Müller-Stach, and C. Peters, [*Period Mappings and Period Domains*](https://doi.org/10.1017/9781316995846), 2nd ed., Cambridge University Press, 2017, §4.4, Theorem 4.4.4.
