# Hastings–Tilman competition–colonization metacommunity model

The Hastings–Tilman metacommunity model extends the Levins metapopulation equation to $n$ strictly hierarchically ranked competitors across a continuum of habitat patches (with optional fraction $D \in [0, 1)$ permanently destroyed), where superior competitors instantaneously displace inferior ones upon colonization.

**Definition.** Fix species count $n \ge 1$, habitat destruction fraction $D \in [0, 1)$ (so total habitable patch fraction is $H = 1 - D \in (0, 1]$), positive colonization rates $c_1, \dots, c_n > 0$, and positive local extinction rates $m_1, \dots, m_n > 0$. Species are ordered from strongest ($i = 1$) to weakest ($i = n$) local competitor: species $i$ can colonize empty habitable patches and patches occupied by any inferior species $j > i$, but is instantaneously displaced whenever a superior species $j < i$ colonizes its patch.

The **Hastings–Tilman competition–colonization ODE system** for patch-occupancy fractions $p = (p_1, \dots, p_n)$ on the simplex $\Delta_H = \{p \in [0, H]^n : \sum_{i=1}^n p_i \le H\}$ is

$$\frac{dp_i}{dt} = c_i\, p_i \left(H - \sum_{j=1}^i p_j\right) - m_i\, p_i - \left(\sum_{j=1}^{i-1} c_j\, p_j\right) p_i \qquad (i = 1, \dots, n),$$

with empty sums equal to $0$. For $n = 1$ and $D = 0$, this reduces directly to the single-species Levins metapopulation equation $\dot{p}_1 = c_1 p_1(1 - p_1) - m_1 p_1$.

## Depends on

- [Levins metapopulation model](../../levins-metapopulation-model/levins.md)

## Proof depends on

None.

## Sources

- A. Hastings, "Disturbance, coexistence, history, and competition for space", *Theoretical Population Biology* 18(3) (1980), 363–373, Sec. 2. <https://doi.org/10.1016/0040-5809(80)90059-3>
- D. Tilman, "Competition and Biodiversity in Spatially Structured Habitats", *Ecology* 75(1) (1994), 2–16, Eqs. (1)–(3). <https://doi.org/10.2307/1939377>
