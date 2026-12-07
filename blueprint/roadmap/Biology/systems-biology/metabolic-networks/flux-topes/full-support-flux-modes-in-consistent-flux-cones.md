# Full-support flux modes in consistent flux cones

This page is about the steady-state flux cone of a metabolic network with irreversible and reversible reactions. It asks this question: when each reaction can carry flux in each of its admissible directions, can a single flux mode that uses all reactions at once do this?

**Setting.** A metabolic network has stoichiometric matrix $N \in \mathbb{R}^{m \times r}$ and a
split of the reaction indices $\{1,\dots,r\}$ into irreversible reactions $I_{\mathrm{irr}}$ and
reversible reactions $I_{\mathrm{rev}}$. The **flux cone** is

$$C = \{ v \in \mathbb{R}^r : N v = 0,\ v_i \ge 0 \text{ for } i \in I_{\mathrm{irr}} \}.$$

Its elements $v$ are **flux modes**, and $v_j$ is the flux through reaction $j$. Every reaction $i$ has the forward direction ($v_i > 0$) as an admissible direction. A reversible reaction $i \in I_{\mathrm{rev}}$ also has the backward direction ($v_i < 0$). The cone $C$ is **consistent** if for every $i$ there is $v \in C$ with $v_i > 0$, and
for every $i \in I_{\mathrm{rev}}$ there is also $v' \in C$ with $v'_i < 0$. A flux mode $v$ has **full support** if all its components are nonzero, that is, $v_j \ne 0$ for all $j$. For $v \in \mathbb{R}^r$, $\operatorname{sign}(v) \in \{-,0,+\}^r$ is the vector of the signs of its components. Sign vectors are partially ordered componentwise by $0 < -$ and $0 < +$ (with $-$ and $+$ incomparable).

**Proposition.** If $C$ is consistent, every reaction in every admissible direction is used by a
flux mode $v \in C$ with full support ($v_j \ne 0$ for all $j$).

## Expansion

The proof is a convex-combination argument. If $v \in C$ has $v_i > 0$ but $v_j = 0$, pick
$w \in C$ with $w_j \ne 0$ in an admissible direction; for small $\lambda \in (0,1)$ the mode
$u = (1-\lambda) v + \lambda w$ stays in $C$, keeps every nonzero sign of $v$, and gains a nonzero
$j$-th entry, so $\operatorname{sign}(u) > \operatorname{sign}(v)$. Repeating fills the support.

## Sources

- M. P. Gerstl, S. Müller, G. Regensburger, J. Zanghellini, "Flux tope analysis: studying the coordination of reaction directions in metabolic networks", Bioinformatics (2019), <https://doi.org/10.1093/bioinformatics/bty550> (PMC6330010). Section 2.4, Proposition 1.
