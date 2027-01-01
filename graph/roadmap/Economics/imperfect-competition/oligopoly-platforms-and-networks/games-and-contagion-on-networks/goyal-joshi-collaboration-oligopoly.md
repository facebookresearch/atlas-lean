# Goyal–Joshi collaboration networks in oligopoly

Under linear-demand Cournot competition where each collaboration link lowers both partners' marginal costs, both endpoints of a new link gain from it when its cost is small, so for small link costs the complete network is the unique pairwise stable network.

**Setting.** There are $n\ge 3$ firms. A network $g$ is an undirected graph on the firms and $\eta_i(g)$ is the degree of firm $i$. Marginal cost is $c_i(g)=\gamma_0-\gamma\eta_i(g)$ with $\gamma>0$ and $\gamma_0>(n-1)\gamma$. Inverse demand is $p=\alpha-\sum_j q_j$ with

$$
\alpha-\gamma_0>(n-1)(n-2)\gamma ,
$$

which guarantees that all firms are active in the Cournot equilibrium of every network. Each link costs each partner $f\ge 0$, and $\pi_i(g)=q_i(g)^2-f\,\eta_i(g)$, where $q_i(g)$ is the equilibrium output. Pairwise stability is defined as on the Jackson–Watts page.

**Theorem (Goyal and Joshi 2003).** The equilibrium outputs are

$$
q_i(g)=\frac{\alpha-\gamma_0+n\gamma\eta_i(g)-\gamma\sum_{j\ne i}\eta_j(g)}{n+1},
$$

and adding a link $ij$ raises $q_i$ and $q_j$ by $\Delta=(n-1)\gamma/(n+1)$. Consequently, if $0\le f\le\Delta^2$, the complete network is the unique pairwise stable network. The other firms lose from the link: each outsider's output falls by $2\gamma/(n+1)$.

**Proof.** Adding $ij$ raises $\eta_i$ and $\eta_j$ by one, which changes the numerator of $q_i$ by $n\gamma-\gamma$. For $q>0$, $(q+\Delta)^2-q^2=2q\Delta+\Delta^2>\Delta^2\ge f$, so both partners strictly gain from any missing link and strictly lose from deleting any existing link.

## Depends on

- [Cournot game with general demand](../oligopoly-and-product-differentiation/cournot-game-general-demand.md)
- [Jackson–Watts improving paths and stochastic stability](jackson-watts-network-evolution.md)

## Proof depends on

None.

## Sources

- Goyal, S. and Joshi, S. (2003). Networks of collaboration in oligopoly. Games and Economic Behavior 43(1), 57–85. [doi:10.1016/s0899-8256(02)00562-6](https://doi.org/10.1016/s0899-8256(02)00562-6)
