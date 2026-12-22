# Pairwise-stable network formation model

The network formation model of Jackson and Wolinsky consists of the following objects.

- **Players and networks.** Let $N=\{1,\dots,n\}$. A network $g$ is a set of unordered pairs $ij=\{i,j\}$ with $i\ne j$, called links. The complete network $g^N$ contains all pairs, and $G=\{g:g\subseteq g^N\}$. Write $g+ij=g\cup\{ij\}$ and $g-ij=g\setminus\{ij\}$.
- **Components.** A component of $g$ is a nonempty maximal connected subnetwork; $C(g)$ is the set of components and $N(h)$ the players of a component $h$.
- **Value functions.** A value function is any $v:G\to\mathbb{R}$; $V$ denotes the set of all value functions. It is *component additive* if $v(g)=\sum_{h\in C(g)}v(h)$ for all $g$; then $v(\varnothing)=0$, since the empty network has no components.
- **Efficiency.** A network $g$ is *efficient* for $v$ (*strongly efficient* in Jackson and Wolinsky's terms) if $v(g)\ge v(g')$ for every $g'\in G$.
- **Allocation rules.** An allocation rule is any map $Y:G\times V\to\mathbb{R}^N$; $Y_i(g,v)$ is player $i$'s payoff in $g$ under $v$. It is *balanced* if $\sum_{i\in N}Y_i(g,v)=v(g)$ for all $g$ and $v$. It is *component balanced* if $\sum_{i\in N(h)}Y_i(g,v)=v(h)$ for every component additive $v$, every $g$, and every $h\in C(g)$; the condition says nothing about value functions that are not component additive. It is *anonymous* if, for every permutation $\varphi$ of $N$, $Y_{\varphi(i)}(g^\varphi,v^\varphi)=Y_i(g,v)$, where $g^\varphi=\{\varphi(i)\varphi(j):ij\in g\}$ and $v^\varphi(g^\varphi)=v(g)$.
- **Pairwise stability.** A network $g$ is *pairwise stable* for $v$ and $Y$ if (1) for every $ij\in g$, $Y_i(g,v)\ge Y_i(g-ij,v)$ and $Y_j(g,v)\ge Y_j(g-ij,v)$, and (2) for every $ij\notin g$, if $Y_i(g+ij,v)\gt Y_i(g,v)$ then $Y_j(g+ij,v)\lt Y_j(g,v)$. So no player wants to cut a link, and no two players both want to add one, with at least one strictly gaining.
- **Connections model.** Fix $0\lt \delta\lt 1$ and a link cost $c\gt 0$. Player $i$'s payoff in $g$ is

    $$u_i(g)=\sum_{j\ne i}\delta^{t(ij)}-c\cdot|\{j:ij\in g\}|,$$

    where $t(ij)$ is the number of links on a shortest path between $i$ and $j$, and $\delta^{t(ij)}=0$ when no path exists. The value is $v(g)=\sum_iu_i(g)$. A *star* is a nonempty network in which every link contains one fixed player, its center.

## Sources

- Matthew O. Jackson and Asher Wolinsky, *A Strategic Model of Social and Economic Networks*, *Journal of Economic Theory* 71(1):44–74, 1996, [doi:10.1006/jeth.1996.0108](https://doi.org/10.1006/jeth.1996.0108), Section 2: graphs and components (Section 2.1, pp. 46–47), value functions, strong efficiency, and allocation rules (Section 2.2, p. 47), and pairwise stability (Section 2.3, p. 48); Section 3.1 (pp. 48–49): the connections model, its symmetric version, and stars; Section 4 (pp. 58–59): anonymity, balance, component additivity (with footnote 11), and component balance.
