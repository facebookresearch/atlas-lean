# Two-sided network game

There are two sides $j \in \{1, 2\}$ of a market, each with a continuum of consumers indexed by $i \in [0, 1]$, and one or
two firms. The game has three stages with observable actions. First, the firms simultaneously choose how many
networks to establish, one or two (when a firm may operate at most one, this stage is trivial). Second, the firms
simultaneously set a registration fee $p^k_j \in \mathbb{R}$ for each established network $k$ on each side $j$; fees may
differ across networks and sides and may be negative. Third, the consumers simultaneously choose which network to join,
if any, each joining at most one. Writing $n^k_j$ for the mass of consumers of side $j$ who join network $k$ and $-j$
for the other side, consumer $i$ of side $j$ gets $u^i_j = 0$ if she joins no network and

$$u^i_j = g^i_j\bigl(n^k_{-j}\bigr) - p^k_j$$

if she joins network $k$, where $g^i_j \colon [0, 1] \to \mathbb{R}$ is strictly increasing with $g^i_j(0) = 0$. Operating a
network costs nothing, so a firm's payoff is $\sum_k \sum_{j = 1}^{2} p^k_j n^k_j$, summed over its networks. The
*reservation value* of consumer $i$ on side $j$ is $g^i_j(1)$.

## Depends on

None.

## Proof depends on

None.

## Sources

- A. Ambrus and R. Argenziano, "Asymmetric networks in two-sided markets", *American Economic Journal: Microeconomics* 1(1):17–52, 2009, <https://doi.org/10.1257/mic.1.1.17>, Section III ("The Model"), pp. 23–25.
