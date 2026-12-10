# Schmid's nilpotent orbit theorem

For a polarized variation of Hodge structure over the punctured disk $\Delta^*$ with unipotent monodromy $T = e^N$, the untwisted period map extends holomorphically across the origin to a flag $F_\infty^\bullet \in \check{D}$ generating a horizontal nilpotent orbit $z \mapsto \exp(zN) F_\infty^\bullet$ that approximates the period map exponentially fast as $\operatorname{Im}(z) \to \infty$.

Let $\Phi : \Delta^* \to \langle T \rangle \backslash D$ be the period map of a polarized variation of integral Hodge structure of weight $k$ over $\Delta^*$ with unipotent monodromy $T = \exp(N)$ (after pulling back along a finite covering $q \mapsto q^m$ if $T$ is quasi-unipotent). Lift $\Phi$ along the universal covering $\mathbb{H} \to \Delta^*$, $z \mapsto q = e^{2\pi i z}$, to a holomorphic horizontal map $\widetilde{\Phi} : \mathbb{H} \to D$ satisfying $\widetilde{\Phi}(z + 1) = \exp(N) \widetilde{\Phi}(z)$.

Define the untwisted map $\tilde\psi : \mathbb{H} \to \check{D}$ by $\tilde\psi(z) = \exp(-z N) \widetilde{\Phi}(z)$. Since $\tilde\psi(z + 1) = \tilde\psi(z)$, it descends to a holomorphic map $\psi : \Delta^* \to \check{D}$.

**Nilpotent orbit theorem (Schmid 1973, Theorem 4.12).**

1. $\psi : \Delta^* \to \check{D}$ extends holomorphically across the origin to a map $\psi : \Delta \to \check{D}$; let $F_\infty^\bullet = \psi(0) \in \check{D}$ be the **limiting Hodge filtration**.
2. The nilpotent operator $N$ is horizontal at $F_\infty^\bullet$: $N(F_\infty^p) \subseteq F_\infty^{p-1}$ for all $p \in \mathbb{Z}$.
3. There exists a constant $\alpha > 0$ such that $\exp(zN) F_\infty^\bullet \in D$ whenever $\operatorname{Im}(z) > \alpha$, so $z \mapsto \exp(zN) F_\infty^\bullet$ is a horizontal **nilpotent orbit** in $D$.
4. For any $G_{\mathbb{R}}$-invariant Riemannian metric $d_D$ on $D$, there exist constants $K, \beta, c > 0$ such that for all $z \in \mathbb{H}$ with $\operatorname{Im}(z) > \alpha$,

$$d_D\bigl(\widetilde{\Phi}(z),\; \exp(zN) F_\infty^\bullet\bigr) \le K\, (\operatorname{Im} z)^\beta\, e^{-2\pi c \operatorname{Im}(z)}.$$

The multivariable generalization holds on $(\Delta^*)^r \times \Delta^s$ for commuting unipotent monodromies $T_j = \exp(N_j)$.

## Expansion

A full expansion should decompose Schmid's proof into:

- Curvature negativity of horizontal slices in $D$ and the Ahlfors–Schwarz distance-decreasing lemma for horizontal holomorphic maps $\mathbb{H} \to D$ (Griffiths–Schmid 1969; Schmid 1973, §2–§3).
- Growth estimates on the Hodge norm of flat sections on vertical strips and Deligne's canonical extension $\widetilde{\mathcal{V}}$ of $(\mathcal{V}, \nabla)$ across $0 \in \Delta$ with logarithmic poles and nilpotent residue $-\frac{1}{2\pi i} N$.
- Holomorphic extension of the Hodge subbundles $\mathcal{F}^p$ to the canonical extension (yielding $F_\infty^\bullet = \psi(0)$) and exponential distance approximation via the $\mathrm{SL}_2$-orbit comparison / asymptotic metric estimates.

## Depends on

- [Monodromy theorem and monodromy weight filtration](monodromy-theorem-and-weight-filtration.md)
- [Period domains and compact duals](period-domains-and-compact-duals.md)
- [Polarized Period Variation](../../../Geometry/not-yet-classified/limiting-hodge-structures/polarized-period-variation.md)

## Proof depends on

- [Monodromy theorem and monodromy weight filtration](monodromy-theorem-and-weight-filtration.md)
- [Period domains and compact duals](period-domains-and-compact-duals.md)
- [Polarized Period Variation](../../../Geometry/not-yet-classified/limiting-hodge-structures/polarized-period-variation.md)

## Sources

- W. Schmid, *Variation of Hodge structure: the singularities of the period mapping*, [Invent. Math. 22 (1973), 211–319](https://doi.org/10.1007/BF01389674), §4, Theorem 4.12.
- J. Carlson, S. Müller-Stach, and C. Peters, [*Period Mappings and Period Domains*](https://doi.org/10.1017/9781316995846), 2nd ed., Cambridge University Press, 2017, §11.2, Theorem 11.2.4.
- C. A. M. Peters and J. H. M. Steenbrink, [*Mixed Hodge Structures*](https://doi.org/10.1007/978-3-540-77017-6), Ergebnisse der Mathematik 52, Springer, 2008, §11.1, Theorem 11.8.
