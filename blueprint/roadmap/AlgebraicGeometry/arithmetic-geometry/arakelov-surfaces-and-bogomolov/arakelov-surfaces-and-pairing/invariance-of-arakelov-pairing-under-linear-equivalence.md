# Invariance of the Arakelov pairing under linear equivalence

Every principal Arakelov divisor $\widehat{\operatorname{div}}(f)$ has zero Arakelov intersection with every Arakelov divisor sharing no finite component, so the Arakelov intersection pairing descends to a unique symmetric bilinear pairing on $\widehat{\operatorname{Pic}}_{\mathrm{adm}}(\mathcal{X})$.

**Theorem (Arakelov, 1974 — Linear-equivalence invariance).** Let $\pi \colon \mathcal{X} \to \operatorname{Spec}\mathcal{O}_K$ be a regular arithmetic surface of generic genus $g \ge 1$. For every nonzero rational function $f \in K(X)^\times$ and every Arakelov divisor $D \in \widehat{\operatorname{Div}}_{\mathrm{Ar}}(\mathcal{X})$ whose finite part has no component in common with $\operatorname{div}_{\mathcal{X}}(f)$,

$$
\bigl(\widehat{\operatorname{div}}(f) \cdot D\bigr)_{\mathrm{Ar}} = 0.
$$

Consequently, via moving lemmas on regular arithmetic surfaces, the Arakelov intersection pairing extends uniquely to a well-defined symmetric bilinear pairing

$$
(\cdot \cdot \cdot)_{\mathrm{Ar}} \colon \widehat{\operatorname{Pic}}_{\mathrm{adm}}(\mathcal{X}) \times \widehat{\operatorname{Pic}}_{\mathrm{adm}}(\mathcal{X}) \longrightarrow \mathbb{R}.
$$

## Proof sketch

By linearity it suffices to check three cases for $D$: (1) $D = F_\sigma$ is an archimedean fiber, where $(\widehat{\operatorname{div}}(f) \cdot F_\sigma)_{\mathrm{Ar}} = \deg(\operatorname{div}_{X_K}(f)) = 0$; (2) $D = V$ is an irreducible vertical component over a prime $\mathfrak{p}$, where the archimedean part vanishes and the finite part equals $\log N(\mathfrak{p}) \cdot \deg_V(\mathcal{O}_{\mathcal{X}}(\operatorname{div}(f))|_V) = 0$; (3) $D = \overline{\{Q\}}$ is an irreducible horizontal divisor (the closure of a closed point $Q \in X(L)$ for a finite extension $L/K$), where the finite part equals $\sum_{\mathfrak{q}} v_{\mathfrak{q}}(f(Q)) \log N(\mathfrak{q}) = -\sum_{\mathfrak{q}} \log |f(Q)|_{\mathfrak{q}}$, and for each embedding $\sigma$ the Green-function identity $\log |f(Q_\sigma)| = \sum_{P} \operatorname{ord}_P(f) \,\mathrm{gr}_{X_\sigma}(P, Q_\sigma) + \int_{X_\sigma} \log |f|_\sigma \,\mu_\sigma$ together with $\lambda_\sigma(\widehat{\operatorname{div}}(f)) = -\int_{X_\sigma} \log |f|_\sigma \,\mu_\sigma$ gives an archimedean contribution of $-\sum_{\tau \colon L \hookrightarrow \mathbb{C}} \log |f(Q)|_\tau$; their sum $-\sum_{v \in \Omega_L} \log |f(Q)|_v$ vanishes by the product formula for the nonzero element $f(Q) \in L^\times$.

## Depends on

- [Arakelov intersection pairing on an arithmetic surface](arakelov-intersection-pairing.md)
- [Arakelov $(1,1)$-form and Arakelov–Green function](../../../algebraic-curves/arakelov-invariants-of-curves/arakelov-green-function.md)
- [Principal Arakelov divisors have degree zero](../../../arakelov-geometry/arakelov-divisors/principal-subgroup-le-degree-zero.md)

## Proof depends on

- [Arakelov intersection pairing on an arithmetic surface](arakelov-intersection-pairing.md)
- [Principal Arakelov divisors have degree zero](../../../arakelov-geometry/arakelov-divisors/principal-subgroup-le-degree-zero.md)

## Sources

- Suren Ju. Arakelov, *Intersection theory of divisors on an arithmetic surface*, Math. USSR Izvestiya 8 (1974), no. 6, 1167–1180, Proposition 3.1, <https://doi.org/10.1070/IM1974v008n06ABEH002141>.
- Serge Lang, *Introduction to Arakelov Theory*, Springer, 1988, Chapter IV, §2, Theorem 2.1, <https://doi.org/10.1007/978-1-4612-1031-3>.
