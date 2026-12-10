# Composite valuation and coarsening of higher-rank valuations

Given a valuation $w$ on a field $K$ with residue field $\kappa(w)$ and a valuation $\bar{v}$ on $\kappa(w)$, the composite valuation $v = \bar{v} \circ w$ has valuation ring $\pi_w^{-1}(\mathcal{O}_{\bar{v}})$ and value group fitting in $0 \to \Gamma_{\bar{v}} \to \Gamma_v \to \Gamma_w \to 0$.

Let $w$ be a valuation on a field $K$ with valuation ring $\mathcal{O}_w$, maximal ideal $\mathfrak{m}_w$, residue field $\kappa(w) = \mathcal{O}_w / \mathfrak{m}_w$, and residue projection $\pi_w : \mathcal{O}_w \twoheadrightarrow \kappa(w)$. Let $\bar{v}$ be a valuation on $\kappa(w)$ with valuation ring $\mathcal{O}_{\bar{v}} \subseteq \kappa(w)$.

The preimage $\mathcal{O}_v = \pi_w^{-1}(\mathcal{O}_{\bar{v}}) \subseteq \mathcal{O}_w$ is a valuation subring of $K$ defining the **composite valuation** $v = \bar{v} \circ w$ (equivalently, $w$ is a **coarsening** of $v$, and $v$ is a **refinement** of $w$). Its residue field is $\kappa(v) \cong \kappa(\bar{v})$, its value group fits into a canonical short exact sequence of ordered abelian groups

$$0 \longrightarrow \Gamma_{\bar{v}} \longrightarrow \Gamma_v \longrightarrow \Gamma_w \longrightarrow 0$$

(identifying $\Gamma_{\bar{v}}$ with the convex subgroup corresponding to $\mathfrak{m}_w \in \operatorname{Spec}(\mathcal{O}_v)$), and $\operatorname{rank}(v) = \operatorname{rank}(w) + \operatorname{rank}(\bar{v})$.

## Depends on

- [Rank of a Krull valuation and correspondence with convex subgroups](krull-valuation-rank-and-convex-subgroups.md)
- [Residue valuation subring](../../../RingTheory/valuation-rings/valuation-subrings-of-field-extensions/residue-valuation-subrings-and-additivity-of-dim/residue-valuation-subring.md)

## Proof depends on

None.

## Sources

- Antonio J. Engler and Alexander Prestel, *Valued Fields*, Springer Monographs in Mathematics, Springer, 2005 ([doi:10.1007/3-540-30035-X](https://doi.org/10.1007/3-540-30035-X)), Section 2.3, pp. 40–44.
- Oscar Zariski and Pierre Samuel, *Commutative Algebra*, Vol. II, Graduate Texts in Mathematics 29, Springer, 1960/1975 ([doi:10.1007/978-3-662-29244-0](https://doi.org/10.1007/978-3-662-29244-0)), Chapter VI, Section 10, pp. 43–47.
