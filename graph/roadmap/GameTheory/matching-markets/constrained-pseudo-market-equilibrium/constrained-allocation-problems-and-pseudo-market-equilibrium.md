# Constrained allocation problems and pseudo-market equilibrium

An *economy* has a finite set $I$ of $N$ agents, a finite set $O$ of $L$ objects with amounts $q_l > 0$, and for each agent $i$ a utility function $u_i : \mathbb R^L_+ \to \mathbb R$. An *assignment* is a vector $x = (x_{i,l})_{i \in I, l \in O}$ with each $x_i \in \mathbb R^L_+$. A *constrained allocation problem* adds a polytope $C$ of *feasible* assignments. Its lower contour set is

$$\mathrm{lcs}(C) = \{x \in \mathbb R^{NL}_+ : x \le x' \text{ for some } x' \in C\}.$$

Fix a finite set $\Omega$ of linear inequalities $c = (a^c, b^c)$, $a^c \cdot x \le b^c$, with $a^c \ge 0$ and $b^c \ge 0$, whose half-spaces intersect $\mathbb R^{NL}_+$ exactly in $\mathrm{lcs}(C)$, normalized to contain exactly one inequality $(a^0, 0)$ with right-hand side $0$. Object $l$ is *forbidden* for $i$ if $a^0_{i,l} > 0$. An inequality $c \ne (a^0, 0)$ is an *individual constraint* of $i$ if $a^c_{j,l} = 0$ for all $j \ne i$; $\Omega_i$ collects them, and $\Omega^*$ collects the remaining inequalities. Agent $i$'s consumption space is

$$X_i = \{x_i \in \mathbb R^L_+ : a^0_i \cdot x_i \le 0,\ a^c_i \cdot x_i \le b^c \text{ for all } c \in \Omega_i\},$$

where $a^c_i = (a^c_{i,l})_{l \in O}$.

Given prices $p = (p_c)_{c \in \Omega^*}$, agent $i$ faces the personalized prices $p_{i,l} = \sum_{c \in \Omega^*} a^c_{i,l}\, p_c$. A pair $(x^*, p^*)$ is a *pseudo-market equilibrium* if (1) each $x^*_i$ maximizes $u_i$ over $\{x_i \in X_i : p^*_i \cdot x_i \le 1\}$, (2) $x^* \in C$, and (3) $p^*_c = 0$ for every $c \in \Omega^*$ with $a^c \cdot x^* < b^c$. Agents $i$ and $j$ are of *equal type* if $X_i = X_j$ and $a^c_i = a^c_j$ for every $c \in \Omega^*$; $i$ *envies* $j$ at $x$ if $u_i(x_j) > u_i(x_i)$, and $x \in C$ is *equal-type envy-free* if no agent envies an agent of equal type.

## Depends on

None: the model uses only finite sets, real vectors, linear inequalities and polytopes.

## Proof depends on

None: a definition has no proof. The source proves that a set $\Omega$ as fixed here exists for every polytope $C$; the definition is stated relative to a given such set.

## Sources

- Federico Echenique, Antonio Miralles and Jun Zhang, "Constrained pseudo-market equilibrium", American Economic Review 111 (2021), 3699–3732, Sections 2.2–2.7, including Lemma 1 and the normalization after it; read in the authors' posted copy marked as the published version. <https://doi.org/10.1257/aer.20201769>
