# Arakelov–Faltings arithmetic adjunction formula

On a regular arithmetic surface $\mathcal{X}/\mathcal{O}_K$ of generic genus $g \ge 1$, the Arakelov metric on the relative dualizing sheaf $\overline{\omega}_{\mathcal{X}/\mathcal{O}_K}$ makes the residue adjunction isomorphism an isometry along every section $E$, yielding $(\overline{\omega}_{\mathcal{X}/\mathcal{O}_K} \cdot E)_{\mathrm{Ar}} + (E \cdot E)_{\mathrm{Ar}} = 0$.

**Theorem (Arakelov–Faltings arithmetic adjunction formula).** Let $\pi \colon \mathcal{X} \to \operatorname{Spec}\mathcal{O}_K$ be a regular arithmetic surface of generic genus $g \ge 1$, and endow the relative dualizing sheaf $\omega_{\mathcal{X}/\mathcal{O}_K}$ with its canonical Arakelov admissible metric at each complex embedding $\sigma \colon K \hookrightarrow \mathbb{C}$ (uniquely characterized by requiring that for every $P \in X_\sigma(\mathbb{C})$, the residue isomorphism $\Omega^1_{X_\sigma}(P)|_P \xrightarrow{\sim} \mathbb{C}$ is an isometry when $\mathcal{O}_{X_\sigma}(P)$ carries the Arakelov metric). Then:

1. (**Section case**) For every section $E \colon \operatorname{Spec}\mathcal{O}_K \to \mathcal{X}$ (identifying $E$ with its image horizontal divisor, with $\overline{\mathcal{O}}_{\mathcal{X}}(E)$ carrying the Arakelov metric), the canonical residue adjunction isomorphism $E^*(\omega_{\mathcal{X}/\mathcal{O}_K} \otimes \mathcal{O}_{\mathcal{X}}(E)) \xrightarrow{\sim} \mathcal{O}_K$ is an isometry, and taking Arakelov degrees gives

$$
\bigl(\overline{\omega}_{\mathcal{X}/\mathcal{O}_K} \cdot E\bigr)_{\mathrm{Ar}} + (E \cdot E)_{\mathrm{Ar}} = 0.
$$

2. (**General horizontal prime divisor**) For an irreducible horizontal divisor $D \subset \mathcal{X}$ whose normalization is $\operatorname{Spec}\mathcal{O}_L$ for a finite extension $L/K$,

$$
\bigl(\overline{\omega}_{\mathcal{X}/\mathcal{O}_K} \cdot D\bigr)_{\mathrm{Ar}} + (D \cdot D)_{\mathrm{Ar}} = \log N_{K/\mathbb{Q}}(\mathfrak{d}_{L/K}) + \sum_{x \in D} \operatorname{length}_{\mathcal{O}_{D, x}}(\widetilde{\mathcal{O}}_{D, x} / \mathcal{O}_{D, x}) \cdot 2 \log \#\kappa(x) \;\ge\; 0,
$$

where $\mathfrak{d}_{L/K}$ is the relative discriminant ideal of $L/K$. Using instead the absolute dualizing sheaf $\overline{\omega}_{\mathcal{X}/\mathbb{Z}} = \overline{\omega}_{\mathcal{X}/\mathcal{O}_K} \otimes \pi^*\omega_{\mathcal{O}_K/\mathbb{Z}}$ adds $\log |D_{K/\mathbb{Q}}|$ to the right-hand side of the section formula.

## Proof sketch

At every complex embedding $\sigma$, the defining property of the Arakelov metric on $\Omega^1_{X_\sigma}$ is precisely that for every $P \in X_\sigma(\mathbb{C})$, the residue map $\Omega^1_{X_\sigma} \otimes \mathcal{O}_{X_\sigma}(P)|_P \xrightarrow{\sim} \mathbb{C}$ has norm $1$. At finite places, since $\mathcal{X}$ is regular and $E$ is a section (hence a Cartier divisor smooth over $\mathcal{O}_K$), the standard algebraic adjunction isomorphism $\omega_{\mathcal{X}/\mathcal{O}_K} \otimes \mathcal{O}_{\mathcal{X}}(E)|_E \cong \omega_{E/\mathcal{O}_K} \cong \mathcal{O}_K$ holds integrally over $\mathcal{O}_K$ without conductor correction. Thus the Hermitian line bundle $E^*(\overline{\omega}_{\mathcal{X}/\mathcal{O}_K} \otimes \overline{\mathcal{O}}_{\mathcal{X}}(E))$ is isometric to the trivial bundle $\overline{\mathcal{O}}_K$, whose Arakelov degree is $0$, giving $(\overline{\omega}_{\mathcal{X}/\mathcal{O}_K} \cdot E)_{\mathrm{Ar}} + (E \cdot E)_{\mathrm{Ar}} = 0$.

## Depends on

- [Invariance of the Arakelov pairing under linear equivalence](invariance-of-arakelov-pairing-under-linear-equivalence.md)
- [Arakelov $(1,1)$-form and Arakelov–Green function](../../../algebraic-curves/arakelov-invariants-of-curves/arakelov-green-function.md)
- [Arakelov invariants of a curve over $\overline{\mathbb{Q}}$](../../../algebraic-curves/arakelov-invariants-of-curves/arakelov-invariants-of-a-curve.md)

## Proof depends on

- [Invariance of the Arakelov pairing under linear equivalence](invariance-of-arakelov-pairing-under-linear-equivalence.md)
- [Arakelov $(1,1)$-form and Arakelov–Green function](../../../algebraic-curves/arakelov-invariants-of-curves/arakelov-green-function.md)

## Sources

- Suren Ju. Arakelov, *Intersection theory of divisors on an arithmetic surface*, Math. USSR Izvestiya 8 (1974), no. 6, 1167–1180, §4, Theorem 4.2, <https://doi.org/10.1070/IM1974v008n06ABEH002141>.
- Gerd Faltings, *Calculus on arithmetic surfaces*, Annals of Mathematics (2) 119 (1984), no. 2, 387–424, §2, p. 394, <https://doi.org/10.2307/2007043>.
- Serge Lang, *Introduction to Arakelov Theory*, Springer, 1988, Chapter IV, §5, Theorem 5.2, <https://doi.org/10.1007/978-1-4612-1031-3>.
