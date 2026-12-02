# Quantitative trade model (Arkolakis–Costinot–Rodríguez-Clare)

A *quantitative trade model* in the sense of Arkolakis, Costinot and Rodríguez-Clare is a world economy with the following primitives, satisfying the three macro-level restrictions R1–R3 below.

**Primitives.**

- Countries $i = 1, \dots, n$; one factor of production, labor, inelastically supplied and immobile across countries, with endowment $L_i$ and wage $w_i$ in country $i$; goods $\omega \in \Omega$, a set of measure $\bar N$, discrete or a continuum (integrals over $\Omega$ are Lebesgue integrals, sums when $\Omega$ is countable).
- Preferences: in each country $i$ a representative agent with Dixit–Stiglitz preferences, whose price index is

    $$P_i = \bigl(\int_{\Omega} p_i(\omega)^{1-\sigma} \, d\omega\bigr)^{1/(1-\sigma)},$$

    with elasticity of substitution $\sigma > 1$ and the convention $p_i(\omega) = +\infty$ when $\omega$ is not available in $i$.

- Technology: for each good a blueprint with destination-specific techniques $t \in T_{ij} = [\underline t, \bar t]$ with $\underline t \ge 0$ and $\bar t > 0$. A firm of country $i$ using techniques $t = \{t_j\}$ to produce quantities $q = \{q_j\}$ has cost

    $$\sum_j \bigl[c_{ij}(w_i, t_j, \omega) q_j + f_{ij}(w_i, w_j, t_j, \omega) \mathbf 1(q_j > 0)\bigr]$$

    with marginal cost $c_{ij} = \tau_{ij} w_i \alpha_{ij}(\omega) t_j^{1/(1-\sigma)}$ and fixed exporting cost $f_{ij} = \xi_{ij} h_{ij}(w_i, w_j) \phi_{ij}(\omega) m_{ij}(t_j)$, where $\tau_{ij} \in [1, +\infty]$ and $\xi_{ij} > 0$ are common to all blueprints, $h_{ij} > 0$ is homogeneous of degree one, $\alpha_{ij}(\omega) > 0$, $\phi_{ij}(\omega) \ge 0$, and $m_{ij} \ge 0$ with $m_{ij}' > 0$ and $m_{ij}'' > 0$.

- Market structure: either perfect competition (free access to all blueprints, $\phi_{ij} \equiv 0$, price-taking firms), or monopolistic competition with restricted entry (an exogenous measure $\bar N_i > 0$ of firms in each country $i$ receives monopoly power over a blueprint, $\sum_i \bar N_i < \bar N$) or with free entry (a firm of country $i$ hires $f_i > 0$ units of labor to acquire monopoly power over a randomly assigned blueprint, and the measure $N_i$ of goods that can be produced in $i$ equates entry costs $w_i f_i$ with expected profits). In every case there are many firms, all goods and labor markets clear, and monopolistic firms maximize profits taking wages, total expenditure and price indices as given.

Let $X_{ij} = \int_{\Omega_{ij}} x_{ij}(\omega) \, d\omega$ be the value of country $j$'s imports from country $i$, $y_j = \sum_i X_{ij}$ country $j$'s total expenditure, $R_j = \sum_i X_{ji}$ its total revenues, $\lambda_{ij} = X_{ij}/y_j$, and $\Pi_j$ country $j$'s aggregate profits gross of entry costs. The *import demand system* is the map from wages $w$, measures of goods $N$ and variable trade costs $\tau$ to the import matrix $X$ given by utility and profit maximization (labor-market clearing and free entry excluded), and

$$\varepsilon^{j}_{ii'} = \partial \ln(X_{ij}/X_{jj})/\partial \ln \tau_{i'j}$$

are its partial elasticities.

**Macro-level restrictions.**

- **R1** (trade is balanced): $\sum_i X_{ij} = \sum_i X_{ji}$ for every country $j$.
- **R2** (aggregate profits are a constant share of revenues): $\Pi_j/R_j$ is constant for every country $j$.
- **R3** (the import demand system is CES): for every importer $j$ and exporters $i, i' \ne j$, $\varepsilon^j_{ii'} = \varepsilon < 0$ if $i = i'$ and $\varepsilon^j_{ii'} = 0$ otherwise; the constant $\varepsilon$, the same at every equilibrium, is the *trade elasticity*.

The stronger restriction **R3′** asks that for every exporter $i$ and importer $j$

$$X_{ij} = \frac{\chi_{ij} N_i (w_i \tau_{ij})^{\varepsilon} y_j}{\sum_{i'=1}^{n} \chi_{i'j} N_{i'} (w_{i'} \tau_{i'j})^{\varepsilon}},$$

where $\chi_{ij}$ depends only on structural parameters other than $\tau$. A *foreign shock* in country $j$ is a change of the labor endowments, entry costs, variable and fixed trade costs from $(L, F, \tau, \xi)$ to $(L', F', \tau', \xi')$ with $L_j' = L_j$, $f_j' = f_j$, $\tau_{jj}' = \tau_{jj}$ and $\xi_{jj}' = \xi_{jj}$. A variable trade cost $\tau_{ij} = +\infty$ ($i \ne j$) means that goods of $i$ cannot be sold in $j$: their price there is $+\infty$ and $X_{ij} = 0$; a foreign shock may set $\tau'_{ij} = +\infty$, and the elasticities in R3 are taken at finite trade costs. Real income in $j$ is $W_j = y_j/P_j$, and $\hat v = v'/v$ is the change of a variable between the initial and the new equilibrium.

## Depends on

No page: the statement is self-contained.

## Proof depends on

No page: a definition has no proof.

## Sources

- C. Arkolakis, A. Costinot and A. Rodríguez-Clare, "New trade models, same old gains?", *American Economic Review* 102(1):94–130, 2012, <https://doi.org/10.1257/aer.102.1.94>: Section II.A (preferences, technology and market structure, price index (7)), Section II.B (bilateral imports (8), restrictions R1, R2, R3 and R3′) and Section II.C (Definition 1 of a foreign shock and real income $W_j$). (Read in the published version.)
