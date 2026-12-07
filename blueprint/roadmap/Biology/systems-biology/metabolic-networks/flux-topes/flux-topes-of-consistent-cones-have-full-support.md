# Flux topes of consistent cones have full support

This page is about flux topes. A flux tope is a subcone of the flux cone of a metabolic network, and it fixes the direction of every reaction. The page asks which reactions a flux tope uses when the flux cone is consistent, that is, when every reaction can carry flux in each of its admissible directions.

**Setting.** A metabolic network has stoichiometric matrix $N \in \mathbb{R}^{m \times r}$ and a
split of the reaction indices $\{1,\dots,r\}$ into irreversible reactions $I_{\mathrm{irr}}$ and
reversible reactions $I_{\mathrm{rev}}$. The **flux cone** is

$$C = \{ v \in \mathbb{R}^r : N v = 0,\ v_i \ge 0 \text{ for } i \in I_{\mathrm{irr}} \}.$$

For $v \in \mathbb{R}^r$, $\operatorname{sign}(v) \in \{-,0,+\}^r$ is the vector of the signs of its components. Sign vectors $\{-,0,+\}^r$ are partially ordered componentwise by $0 < -$ and $0 < +$ (with $-$ and
$+$ incomparable). Let $\operatorname{sign}(C) = \{\operatorname{sign}(v) : v \in C\}$. For a
**maximal** element $\tau$ of $\operatorname{sign}(C)$, the pointed subcone

$$C_{\le \tau} = \{ v \in C : \operatorname{sign}(v) \le \tau \}$$

is a **flux tope** (FT): the set of all steady-state fluxes that use every reaction in a fixed
direction (or not at all). A flux tope $C_{\le\tau}$ has **full support** if $\tau \in \{-,+\}^r$, that is, if $\tau$ has no zero entry. The cone $C$ is **consistent** if for every $i$ there is $v \in C$ with $v_i > 0$, and
for every $i \in I_{\mathrm{rev}}$ there is also $v' \in C$ with $v'_i < 0$.

**Proposition.** If $C$ is consistent, every flux tope has full support: each maximal sign vector
$\tau \in \operatorname{sign}(C)$ lies in $\{-,+\}^r$.

## Expansion

The proof is a convex-combination argument. If a maximal $\tau$ had a zero entry, mixing a mode with sign $\tau$ and a full-support
mode would produce a strictly larger sign vector, contradicting maximality. Consistency can be
enforced by flux variability analysis, which removes blocked reactions and fixes the direction of
reversible reactions that can run only one way; after that, flux topes are in bijection with
admissible full sign vectors.

## Sources

- M. P. Gerstl, S. Müller, G. Regensburger, J. Zanghellini, "Flux tope analysis: studying the coordination of reaction directions in metabolic networks", Bioinformatics (2019), <https://doi.org/10.1093/bioinformatics/bty550> (PMC6330010). Section 2.4, Proposition 2.
