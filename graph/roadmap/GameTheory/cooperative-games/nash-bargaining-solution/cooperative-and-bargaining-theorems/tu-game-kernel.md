# Kernel of a TU game

The kernel of a transferable-utility game is the set of imputations, relative to a coalition structure, at which no partner outweighs another in maximal surplus unless that other partner is already held down to its individual worth.

**Setting.** A TU game is a pair $(N,v)$ with a finite nonempty player set $N$ and $v:2^N\to\mathbb{R}$, $v(\emptyset)=0$. A coalition structure is a partition $\mathcal{B}=\{B_1,\dots,B_m\}$ of $N$ into nonempty coalitions. For $x\in\mathbb{R}^N$ and $S\subseteq N$ write $x(S)=\sum_{i\in S}x_i$, with $x(\emptyset)=0$. The imputation set is

$$
I(N,v,\mathcal{B})=\{x\in\mathbb{R}^N: x(B_k)=v(B_k)\ \text{for all }k,\ x_i\ge v(\{i\})\ \text{for all }i\in N\},
$$

which is nonempty exactly when $v(B_k)\ge\sum_{i\in B_k}v(\{i\})$ for every $k$. For distinct players $i,j$ the maximal surplus of $i$ over $j$ at $x$ is

$$
s_{ij}(x)=\max\{v(S)-x(S): S\subseteq N,\ i\in S,\ j\notin S\}.
$$

**Definition (Davis and Maschler 1965).** The kernel $\mathcal{K}(N,v,\mathcal{B})$ is the set of $x\in I(N,v,\mathcal{B})$ such that for every $k$ and all distinct $i,j\in B_k$,

$$
\bigl(s_{ij}(x)-s_{ji}(x)\bigr)\bigl(x_j-v(\{j\})\bigr)\le 0 .
$$

**Conventions.** Equivalently, whenever $s_{ij}(x)>s_{ji}(x)$ for partners $i,j$, player $j$ receives exactly $v(\{j\})$. The maximum defining $s_{ij}$ ranges over a finite nonempty family (it contains $\{i\}$). Singleton blocks of $\mathcal{B}$ impose no condition, and the case without a coalition structure is $\mathcal{B}=\{N\}$. The prekernel drops individual rationality and requires $s_{ij}(x)=s_{ji}(x)$ for all partners.

## Depends on

None.

## Proof depends on

None.

## Sources

- Davis, M., and Maschler, M. (1965). The kernel of a cooperative game. Naval Research Logistics Quarterly 12, 223-259. [doi:10.1002/nav.3800120303](https://doi.org/10.1002/nav.3800120303)
