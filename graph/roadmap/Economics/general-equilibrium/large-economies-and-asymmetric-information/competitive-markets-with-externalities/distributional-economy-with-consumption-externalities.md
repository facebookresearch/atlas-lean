# Distributional economy with consumption externalities

There are $L \ge 1$ divisible and $M \ge 0$ indivisible goods; the commodity and price space is $\mathbb{R}^{L+M}$, prices are normalized to the simplex $\Delta = \{p \in \mathbb{R}^{L+M} : \sum_i p_i = 1,\ p \ge 0\}$, and individual consumption sets are $X = \mathbb{R}^L_+ \times \mathbb{Z}^M_+$. Production is a closed convex cone $Y \subseteq \mathbb{R}^{L+M}$ with $Y \cap (-Y) = \{0\}$, $-\mathbb{R}^{L+M}_+ \subseteq Y$ and $Y \cap \mathbb{R}^{L+M}_+ = \{0\}$.

Observable characteristics form a complete separable metric space $T$ with a probability measure $\tau$. A distribution $\sigma$ on $T \times X$ is *integrable* if $\int |x|\, d\sigma < \infty$; $\mathcal D(\tau)$ is the set of integrable distributions with marginal $\tau$ on $T$, $\mathcal D_n(\tau)$ the subset with $\int |x|\, d\sigma \le n$, and $\mathcal D(\tau) = \bigcup_n \mathcal D_n(\tau)$ carries the direct limit of the weak topologies. A *preference relation with externalities* is a relation $\rho$ on $X \times \mathcal D(\tau)$ that is irreflexive, transitive, negatively transitive, strictly monotone in own consumption ($(x, \sigma)\, \rho\, (x', \sigma)$ whenever $x > x'$) and open; the space $\mathcal P$ of these relations carries the topology of closed convergence of not-better-than sets restricted to compact sets of distributions.

- An *economy* is a tuple $\langle T, \tau, Y, \lambda\rangle$ where $\lambda$ is a probability measure on $T \times \mathcal P \times X$, the distribution of observable characteristics, preferences and endowments, with marginal $\tau$ on $T$ and finite aggregate endowment $\int |e|\, d\lambda < \infty$.
- *Endowments are desirable* if for $\lambda$-almost every $(t, \rho, e)$ the endowment is strictly preferred, $(e, \sigma)\, \rho\, ((0, x_M), \sigma)$, to every bundle with no divisible goods, $x_M \in \mathbb{Z}^M_+$, for every $\sigma \in \mathcal D(\tau)$. *All goods are available in the aggregate* if

    $$\bigl(Y + \int e\, d\lambda\bigr) \cap \mathbb{R}^{L+M}_{++} \ne \emptyset.$$

- An *equilibrium* is a price $p \in \Delta$, a production $y \in Y$ and a probability measure $\mu$ on $T \times \mathcal P \times X \times X$ such that: the marginal of $\mu$ on $T \times \mathcal P \times X$ is $\lambda$; $\mu$-almost every agent $(t, \rho, e, x)$ has $p \cdot x \le p \cdot e$; $p \cdot y = \sup_{y' \in Y} p \cdot y'$; $\int x\, d\mu = y + \int e\, d\lambda$; and, writing $\mu_{14}$ for the marginal of $\mu$ on $T \times X$ (own characteristic and consumption), for $\mu$-almost every $(t, \rho, e, x)$ no $x' \in X$ with $p \cdot x' \le p \cdot e$ has $(x', \mu_{14})\, \rho\, (x, \mu_{14})$.
- The economy admits an *individualistic representation* if $\lambda = (\mathrm{id}_T, \varphi)_*\tau$ for a measurable $\varphi : T \to \mathcal P \times X$, and then an equilibrium does if moreover $\mu = (\mathrm{id}_T, \varphi, f)_*\tau$ for a measurable $f : T \to X$: agents with the same observable characteristic choose the same bundle.

## Depends on

None.

## Proof depends on

None.

## Sources

- M. Noguchi and W. R. Zame, "Competitive markets with externalities", *Theoretical Economics* 1(2):143–166, 2006, <http://econtheory.org/ojs/index.php/te/article/viewFile/20060143/610/19>: Section 3 (the commodity and price spaces, production cone, consumption sets, distributions $\mathcal D(\tau)$ and $\mathcal D_n(\tau)$, preference relations, Proposition 1, economies, desirable endowments, equilibrium (a)–(e)), Section 3.1 (individualistic representations), Section 4 (Theorems 1 and 2) and Examples 1–3 of Section 5.
