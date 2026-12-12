# Nonemptiness of the kernel and its inclusion in the bargaining set

Whenever imputations exist, the kernel of a TU game with a coalition structure is nonempty, contains the nucleolus, and lies inside the Aumann-Maschler bargaining set, so that bargaining set is nonempty too.

**Setting.** Let $(N,v)$ be a TU game, $\mathcal{B}$ a coalition structure, and assume the imputation set $I=I(N,v,\mathcal{B})$ is nonempty, i.e. $v(B)\ge\sum_{i\in B}v(\{i\})$ for every $B\in\mathcal{B}$. For $x\in\mathbb{R}^N$ let $\theta(x)\in\mathbb{R}^{2^N}$ list the excesses $e(S,x)=v(S)-x(S)$, $S\subseteq N$, in nonincreasing order. The nucleolus $\nu(N,v,\mathcal{B})$ is the element of $I$ at which $\theta$ is lexicographically minimal; it exists and is unique because $I$ is nonempty, compact and convex.

**Theorem (Davis and Maschler 1965; Maschler and Peleg 1966).** Let $\mathcal{K}$ be the kernel and $\mathcal{M}_1^{(i)}$ the bargaining set of $(N,v,\mathcal{B})$. Then

$$
\nu(N,v,\mathcal{B})\in\mathcal{K}(N,v,\mathcal{B})\subseteq\mathcal{M}_1^{(i)}(N,v,\mathcal{B}).
$$

In particular the kernel and the bargaining set are nonempty.

**Conventions.** Davis and Maschler proved the inclusion of the kernel in the bargaining set, and nonemptiness of the kernel was proved by fixed-point methods in the Davis-Maschler and Maschler-Peleg papers; the route through the nucleolus is due to Schmeidler (1969).

## Depends on

- [Kernel of a TU game](tu-game-kernel.md)
- [Aumann-Maschler bargaining set](aumann-maschler-bargaining-set.md)

## Proof depends on

None.

## Expansion

- Existence and uniqueness of the nucleolus follow from continuity of $\theta$ and strict quasi-convexity of the lexicographic order on convex sets.
- If $x\in I$, $s_{ij}(x)>s_{ji}(x)$ and $x_j>v(\{j\})$ for partners $i,j$, transferring a small amount from $j$ to $i$ lowers every maximal excess among coalitions separating them in the right direction and lexicographically improves $\theta$; so the nucleolus is in the kernel.
- Given an objection $(y,C)$ of $i$ against $j$ at a kernel point $x$: if $x_j=v(\{j\})$, $(x_j,\{j\})$ counters; otherwise $s_{ji}(x)\ge s_{ij}(x)\ge v(C)-x(C)$, and a coalition $D$ attaining $s_{ji}(x)$ has enough surplus to pay $y_k$ on $D\cap C$ and at least $x_k$ on $D\setminus C$.

## Sources

- Davis, M., and Maschler, M. (1965). The kernel of a cooperative game. Naval Research Logistics Quarterly 12, 223-259. [doi:10.1002/nav.3800120303](https://doi.org/10.1002/nav.3800120303)
- Maschler, M., and Peleg, B. (1966). A characterization, existence proof and dimension bounds for the kernel of a game. Pacific Journal of Mathematics 18, 289-328. [doi:10.2140/pjm.1966.18.289](https://doi.org/10.2140/pjm.1966.18.289)
