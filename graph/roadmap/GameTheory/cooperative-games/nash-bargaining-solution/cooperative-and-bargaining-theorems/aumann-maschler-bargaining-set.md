# Aumann-Maschler bargaining set

The Aumann-Maschler bargaining set collects the individually rational payoff configurations at which every objection one partner raises against another, by proposing a profitable coalition without him, can be answered by a counterobjection.

**Setting.** Let $(N,v)$ be a TU game with finite nonempty $N$ and $v(\emptyset)=0$, and let $\mathcal{B}$ be a coalition structure (a partition of $N$ into nonempty coalitions). Write $x(S)=\sum_{i\in S}x_i$. A payoff vector $x\in\mathbb{R}^N$ is an individually rational configuration if $x(B)=v(B)$ for every $B\in\mathcal{B}$ and $x_i\ge v(\{i\})$ for all $i$; the set of these is $I(N,v,\mathcal{B})$.

**Definition (Aumann and Maschler 1964).** Let $x\in I(N,v,\mathcal{B})$ and let $i\ne j$ lie in the same block of $\mathcal{B}$.

- An objection of $i$ against $j$ at $x$ is a pair $(y,C)$ with $C\subseteq N$, $i\in C$, $j\notin C$, $y\in\mathbb{R}^C$, $y(C)=v(C)$ and $y_k>x_k$ for all $k\in C$.
- A counterobjection of $j$ to $(y,C)$ is a pair $(z,D)$ with $D\subseteq N$, $j\in D$, $i\notin D$, $z\in\mathbb{R}^D$, $z(D)=v(D)$, $z_k\ge y_k$ for all $k\in D\cap C$ and $z_k\ge x_k$ for all $k\in D\setminus C$.

The bargaining set $\mathcal{M}_1^{(i)}(N,v,\mathcal{B})$ is the set of $x\in I(N,v,\mathcal{B})$ at which every objection of any player against a partner in the same block has a counterobjection.

**Conventions.** The superscript refers to individual rationality and the subscript to objections of one player against one player. This is the standard form with strict gain for every member of the objecting coalition. Every core element of $(N,v,\mathcal{B})$, i.e. every $x\in I(N,v,\mathcal{B})$ with $x(S)\ge v(S)$ for all $S$, admits no objection and hence lies in $\mathcal{M}_1^{(i)}$. Taking $\mathcal{B}=\{N\}$ gives the bargaining set of the grand coalition.

## Depends on

None.

## Proof depends on

None.

## Sources

- Aumann, R. J., and Maschler, M. (1964). The bargaining set for cooperative games. In M. Dresher, L. S. Shapley and A. W. Tucker (eds.), Advances in Game Theory, Annals of Mathematics Studies 52, Princeton University Press, 443-476. [doi:10.1515/9781400882014-022](https://doi.org/10.1515/9781400882014-022)
