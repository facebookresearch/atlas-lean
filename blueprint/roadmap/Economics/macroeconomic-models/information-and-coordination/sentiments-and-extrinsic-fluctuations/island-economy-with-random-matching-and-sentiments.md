# Island economy with random matching and sentiments

This page records the economy of the source's Section 2.

**Islands and technology.** A continuum of islands $i \in [0, 1]$ each has a representative household and a locally owned firm, all price takers. Time is
discrete, and each period has two stages: employment and production in stage 1, trade and consumption in stage 2. Island $i$ produces its own good with

$$y_{it} = A_in_{it}^\theta k_{it}^{1-\theta},\qquad \theta \in (0, 1),$$

where $n_{it}$ is labor and $k_{it}$ is land. Productivity $A_i$ is constant over time, with cross-sectional density $F_A$ on a compact set $\mathcal A \subset \mathbb R_+$; the distribution and the
map $i \mapsto A_i$ are common knowledge.

**Households.** Preferences are $\sum_t\beta^t[U(c_{it}, c^*_{it}) - V(n_{it})]$ with $\beta \in (0, 1)$,

$$U(c, c^*) = \Bigl(\frac{c}{1 - \eta}\Bigr)^{1-\eta}\Bigl(\frac{c^*}{\eta}\Bigr)^\eta,\qquad V(n) = \frac{n^\epsilon}{\epsilon},\qquad \eta \in (0, 1),\ \epsilon > 1,$$

where $c_{it}$ and $c^*_{it}$ are consumption of the home and the foreign good, $w_{it}$, $r_{it}$ and $\pi_{it}$ are the wage, land rent and profit, $K$ is the land endowment
and $k_{it} = K$ in equilibrium. The budget is

$$p_{it}c_{it} + p^*_{it}c^*_{it} \le w_{it}n_{it} + r_{it}K + \pi_{it} .$$

**Matching and information.** Matching is uniform and i.i.d. over time; in stage 2 the two islands of a match meet and trade, and they choose
employment and production in stage 1 before learning their match. In stage 1 island $i$ receives a signal $x_{it}$ from a compact set $X_t$, whose joint distribution
in the population may depend on an extrinsic shock $\xi_t$ from a compact set $\Xi$ that does not move fundamentals or beliefs about them. Information sets are
updated by $\omega_{it} = (z_{i,t-1}, x_{it})$ and $z_{it} = (\omega_{it}, \omega_{m_t(i)t})$, with $z_{i,-1} = A_i$, where $m_t(i)$ is $i$'s match. The joint distribution of $(\omega_{it}, \omega_{jt}, \xi^t)$ in a match has a continuous density.

**Equilibrium (Definition 1).** An equilibrium is a collection of continuous allocation and price functions of the local states such that allocations are
optimal for households and firms given prices and expectations, prices clear all markets, and expectations are rational.

The source then shows that equilibrium output and terms of trade solve its fixed-point problem (6)–(7), with $\vartheta = \theta/\epsilon$, which is the setting of the
[output–beliefs fixed point](existence-and-uniqueness-of-the-output-beliefs-fixed-point.md); the derivation of (3)–(7) and the asset-market remarks are not stated here.

## Depends on

None.

## Proof depends on

None.

## Sources

- G.-M. Angeletos and J. La'O, "Sentiments", *Econometrica* 81(2):739–779, 2013, <https://doi.org/10.3982/ecta10008>, Section 2, equations (1)–(2), footnote 5 and Definition 1 (pp.743–747), and Section 3, Proposition 1 (p.748).
