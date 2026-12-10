# Étaleness of a flat algebra at a prime

Let `S` be a flat `R`-algebra of finite
presentation, `q` a prime of `S` and `p` the prime of `R` under it. Then `S` is étale over `R` at
`q` if and only if the residue field extension `κ(q) / κ(p)` is finite separable and `p S_q` is the maximal
ideal of `S_q`, that is, if and only if the fibre of `S` over `p` is unramified, hence étale, at
`q`. This is the Stacks project, Morphisms of Schemes, Lemma 29.37.15 (Tag 02GU), conditions (1)
and (6), for a flat morphism.

## Remarks

The source's version, condition (6) of the lemma: "The local ring map $\mathcal{O}_{S, s} \to \mathcal{O}_{X, x}$ is flat, we have $\mathfrak m_s\mathcal{O}_{X, x} = \mathfrak m_x$ and the field extension $\kappa(x)/\kappa(s)$ is finite separable", for a morphism $f \colon X \to S$ locally of finite presentation, $x \in X$ and $s = f(x)$.

## Expansion

Derived here, not stated in the source: the extension $\kappa(q)/\kappa(p)$ being separable in the sense of the Stacks project's Definition 10.42.1 (Tag 030O), that every finitely generated subextension is separably generated, does not suffice. For a field $k$, the polynomial ring $S = k[t]$ is a flat $k$-algebra of finite presentation. At $q = (0)$, over $p = (0)$, the extension $\kappa(q)/\kappa(p) = k(t)/k$ is separably generated, by the transcendence basis $\{t\}$, hence separable in that sense, and $pS_q = 0$ is the maximal ideal of the field $S_q = k(t)$. But $S$ is not étale over $k$ at $q$: $\Omega_{S/k} = S\,dt$ is free of rank one, so $\Omega_{S/k} \otimes_S \kappa(q) \ne 0$, while condition (5) of the lemma asks it to vanish at an étale point.

## Sources

- The Stacks project, Morphisms of Schemes, Lemma 29.37.15, <https://stacks.math.columbia.edu/tag/02GU>; Definition 10.42.1, <https://stacks.math.columbia.edu/tag/030O>.
