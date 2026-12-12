# Microlocal Morse lemma (non-characteristic deformation)

If a smooth real-valued function $\varphi \colon X \to \mathbb{R}$ is proper on $\operatorname{supp}(F)$ and its differential $d\varphi$ avoids $\operatorname{SS}(F)$ over a half-open energy interval $[a, b)$, then the sheaf cohomology of $F$ does not change across the sublevel sets $\{\varphi < t\}$ for $t \in [a, b]$.

**Theorem (Microlocal Morse lemma).** Let $X$ be a $C^\infty$ manifold, $F \in D^b(\mathbf{k}_X)$, and $\varphi \in C^\infty(X; \mathbb{R})$ a smooth function whose restriction to $\operatorname{supp}(F)$ is proper. Fix real numbers $-\infty < a < b \le +\infty$, and assume that

$$
(x, d\varphi(x)) \notin \operatorname{SS}(F) \qquad \text{for all } x \in X \text{ with } a \le \varphi(x) < b.
$$

Then the canonical restriction morphism in $D^b(\mathbf{k})$

$$
R\Gamma(\{x \in X : \varphi(x) < b\}; F) \xrightarrow{\sim} R\Gamma(\{x \in X : \varphi(x) < a\}; F)
$$

is an isomorphism (taking $F = \mathbf{k}_X$ recovers classical Morse deformation across noncritical intervals).

## Depends on

- [Kashiwara–Schapira microsupport $\operatorname{SS}(F)$](kashiwara-schapira-microsupport.md)
- [Conic closedness, base support, and triangle inequality for microsupport](microsupport-conic-closedness-and-triangle-inequality.md)

## Proof depends on

- [Kashiwara–Schapira microsupport $\operatorname{SS}(F)$](kashiwara-schapira-microsupport.md)
- [Conic closedness, base support, and triangle inequality for microsupport](microsupport-conic-closedness-and-triangle-inequality.md)

## Sources

- Masaki Kashiwara and Pierre Schapira, *Sheaves on Manifolds*, Grundlehren der mathematischen Wissenschaften 292, Springer, 1990, Proposition 2.7.2 and Corollary 5.4.19, [DOI: 10.1007/978-3-662-02661-8](https://doi.org/10.1007/978-3-662-02661-8).
