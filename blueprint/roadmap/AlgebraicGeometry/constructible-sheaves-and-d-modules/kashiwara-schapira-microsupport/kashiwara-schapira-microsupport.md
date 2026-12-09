# Kashiwara–Schapira microsupport $\operatorname{SS}(F)$

Let $X$ be a real $C^\infty$ manifold of dimension $n \ge 1$, $\mathbf{k}$ a commutative unital ring, and $F \in D^b(\mathbf{k}_X)$ an object of the bounded derived category of sheaves of $\mathbf{k}$-modules on $X$. The Kashiwara–Schapira microsupport $\operatorname{SS}(F) \subseteq T^*X$ records the codirections along which local sections of $F$ fail to propagate across smooth level hypersurfaces.

**Definition (Kashiwara–Schapira).** An open subset $U \subseteq T^*X$ is disjoint from $\operatorname{SS}(F)$ if for every point $x_0 \in X$ and every real-valued smooth function $\varphi \in C^\infty(V; \mathbb{R})$ defined on an open neighborhood $V \subseteq X$ of $x_0$ such that $(x_0, d\varphi(x_0)) \in U$, the stalk of derived sections supported in the closed superlevel set $\{x \in V : \varphi(x) \ge \varphi(x_0)\}$ vanishes at $x_0$:

$$
\bigl(R\Gamma_{\{\varphi \ge \varphi(x_0)\}}(F)\bigr)_{x_0} \cong 0 \qquad \text{in } D^b(\mathbf{k}).
$$

Equivalently, the stalk restriction morphism

$$
\varinjlim_{W \ni x_0} R\Gamma(W; F) \longrightarrow \varinjlim_{W \ni x_0} R\Gamma(W \cap \{\varphi < \varphi(x_0)\}; F)
$$

is a quasi-isomorphism for every such $(x_0, \varphi)$. The *microsupport* (or *singular support*) $\operatorname{SS}(F) \subseteq T^*X$ is the complement of the union of all such open sets $U$.

## Depends on

- [Canonical symplectic structure and Hamilton vector fields on $T^*X$](../../../Analysis/operator-theory/fourier-integral-operators/canonical-symplectic-structure-on-cotangent-bundle.md)

## Proof depends on

- [Canonical symplectic structure and Hamilton vector fields on $T^*X$](../../../Analysis/operator-theory/fourier-integral-operators/canonical-symplectic-structure-on-cotangent-bundle.md)

## Sources

- Masaki Kashiwara and Pierre Schapira, *Sheaves on Manifolds*, Grundlehren der mathematischen Wissenschaften 292, Springer, 1990, Definition 5.1.2, [DOI: 10.1007/978-3-662-02661-8](https://doi.org/10.1007/978-3-662-02661-8).
