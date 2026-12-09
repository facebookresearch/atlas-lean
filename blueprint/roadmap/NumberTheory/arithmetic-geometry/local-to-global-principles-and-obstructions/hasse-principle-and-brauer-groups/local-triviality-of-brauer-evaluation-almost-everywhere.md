# Almost-everywhere local triviality of Brauer evaluations

For a proper variety $X$ over a number field $K$ and any Brauer class $\mathcal{A} \in \operatorname{Br}(X)$, the local evaluation $\mathcal{A}(P_v) \in \operatorname{Br}(K_v)$ vanishes for every $P_v \in X(K_v)$ at all but finitely many places $v$ of $K$.

**Lemma (Spreading out and vanishing at almost all places).** Let $K$ be a number field, let $X$ be a proper $K$-variety, and let $\mathcal{A} \in \operatorname{Br}(X)$. Then there exists a finite set $S$ of places of $K$ (containing all archimedean places) such that for every place $v \notin S$ and every local point $P_v \in X(K_v)$,

$$
\mathcal{A}(P_v) := P_v^*(\mathcal{A}) = 0 \in \operatorname{Br}(K_v),
$$

and consequently $\operatorname{inv}_v(\mathcal{A}(P_v)) = 0$ in $\mathbb{Q}/\mathbb{Z}$. Moreover, for every place $v$ of $K$, the evaluation map $X(K_v) \to \mathbb{Q}/\mathbb{Z}$, $P_v \mapsto \operatorname{inv}_v(\mathcal{A}(P_v))$, is locally constant with respect to the $v$-adic topology on $X(K_v)$.

## Proof sketch

Choose a finite set $S$ of places containing all archimedean places such that $X$ spreads out to a proper $\mathcal{O}_{K,S}$-scheme $\mathcal{X} \to \operatorname{Spec}\mathcal{O}_{K,S}$ and $\mathcal{A}$ extends to a class $\widetilde{\mathcal{A}} \in \operatorname{Br}(\mathcal{X})$ (using $\varinjlim_S H^2_{\mathrm{\acute{e}t}}(\mathcal{X}_S, \mathbb{G}_m) = H^2_{\mathrm{\acute{e}t}}(X, \mathbb{G}_m)$). For any $v \notin S$, properness of $\mathcal{X}$ gives $\mathcal{X}(\mathcal{O}_v) = X(K_v)$ by the valuative criterion, so any $P_v \in X(K_v)$ extends to $\widetilde{P}_v \colon \operatorname{Spec}\mathcal{O}_v \to \mathcal{X}$. Thus $\mathcal{A}(P_v)$ lies in the image of $\operatorname{Br}(\mathcal{O}_v) \to \operatorname{Br}(K_v)$. Since $\mathcal{O}_v$ is a complete discrete valuation ring with finite residue field $\mathbb{F}_v$, $\operatorname{Br}(\mathcal{O}_v) \cong \operatorname{Br}(\mathbb{F}_v) = 0$ by Wedderburn's theorem and Hensel lifting, whence $\mathcal{A}(P_v) = 0$. Local constancy on $X(K_v)$ follows from the implicit function theorem / Hensel lifting on an étale trivializing cover.

## Depends on

- [Cohomological and Azumaya Brauer groups of a scheme](cohomological-brauer-group-of-a-scheme.md)
- [Brauer–Hasse–Noether exact sequence](brauer-hasse-noether-exact-sequence.md)

## Proof depends on

- [Cohomological and Azumaya Brauer groups of a scheme](cohomological-brauer-group-of-a-scheme.md)
- [Brauer–Hasse–Noether exact sequence](brauer-hasse-noether-exact-sequence.md)

## Sources

- Bjorn Poonen, *Rational Points on Varieties*, Graduate Studies in Mathematics 186, American Mathematical Society, 2017, §8.2, <https://doi.org/10.1090/gsm/186>.
- Alexei N. Skorobogatov, *Torsors and Rational Points*, Cambridge Tracts in Mathematics 144, Cambridge University Press, 2001, §5.2, <https://doi.org/10.1017/CBO9780511549588>.
