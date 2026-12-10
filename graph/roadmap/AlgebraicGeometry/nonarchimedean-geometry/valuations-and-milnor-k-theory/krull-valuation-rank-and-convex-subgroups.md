# Rank of a Krull valuation and correspondence with convex subgroups

For a Krull valuation $v$ on a field $K$ with value group $\Gamma_v$ and valuation ring $\mathcal{O}_v$, prime ideals of $\mathcal{O}_v$ are in order-reversing bijection with convex subgroups of $\Gamma_v$ and with valuation overrings of $\mathcal{O}_v$.

Let $v : K^\times \twoheadrightarrow \Gamma_v$ be a Krull valuation on a field $K$ taking values in a totally ordered abelian group $(\Gamma_v, +, \le)$, with valuation ring $\mathcal{O}_v = \{x \in K^\times : v(x) \ge 0\} \cup \{0\}$. A subgroup $\Delta \subseteq \Gamma_v$ is **convex** (or **isolated**) if $0 \le \gamma \le \delta$ with $\delta \in \Delta$ implies $\gamma \in \Delta$. Then the maps sending a prime ideal $\mathfrak{p} \in \operatorname{Spec}(\mathcal{O}_v)$ to the convex subgroup $\Delta_{\mathfrak{p}} = \{\gamma \in \Gamma_v : \pm\gamma \notin v(\mathfrak{p} \setminus \{0\})\} \subseteq \Gamma_v$ and to the valuation overring $(\mathcal{O}_v)_{\mathfrak{p}}$ (with value group $\Gamma_v / \Delta_{\mathfrak{p}}$) are each order-reversing bijections (while convex subgroups of $\Gamma_v$ and valuation overrings $\mathcal{O}_v \subseteq \mathcal{O}_w \subseteq K$ correspond order-preservingly).

The **rank** of $v$ is the order type (or cardinality, when finite) of the set of nonzero prime ideals of $\mathcal{O}_v$, equal to the Krull dimension $\dim(\mathcal{O}_v)$. In particular, $v$ has rank $1$ if and only if $\Gamma_v \neq \{0\}$ is Archimedean, i.e., embeds order-preservingly into $(\mathbb{R}, +)$.

## Depends on

- [Additivity of Krull dimension for composite valuation rings](../../../RingTheory/valuation-rings/valuation-subrings-of-field-extensions/residue-valuation-subrings-and-additivity-of-dim/ring-krull-dim-eq-ring-krull-dim-residue.md)
- [Proper valuation subrings are not fields](../../../RingTheory/valuation-rings/valuation-subrings-of-field-extensions/not-is-field-of-ne-top.md)

## Proof depends on

- [Additivity of Krull dimension for composite valuation rings](../../../RingTheory/valuation-rings/valuation-subrings-of-field-extensions/residue-valuation-subrings-and-additivity-of-dim/ring-krull-dim-eq-ring-krull-dim-residue.md)
- [Proper valuation subrings are not fields](../../../RingTheory/valuation-rings/valuation-subrings-of-field-extensions/not-is-field-of-ne-top.md)

## Sources

- Antonio J. Engler and Alexander Prestel, *Valued Fields*, Springer Monographs in Mathematics, Springer, 2005 ([doi:10.1007/3-540-30035-X](https://doi.org/10.1007/3-540-30035-X)), Section 2.1 and Section 2.3, Proposition 2.1.1 and Theorem 2.3.4, pp. 26–30 and 42–44.
