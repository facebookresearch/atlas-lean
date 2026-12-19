# Cross-branch f2 additivity through an ancestral sample

**Lemma (Patterson et al., “Additivity of F2 along a tree branch,” Figure 1B).** Let $T=(V,E)$ be a rooted tree with edges directed away from the root. Whenever $B$ is a descendant of $A$ or equals $A$, write $P(A,B)$ for the edge set of the directed path from $A$ to $B$. Let $U,Y,S,X\in V$. Assume that each of $Y$ and $X$ is either a descendant of $U$ or equal to $U$, that the directed paths with edge sets $P(U,Y)$ and $P(U,X)$ are edge-disjoint, and that $S$ lies on the directed path from $U$ to $X$.

Let $(p_v)_{v\in V}$ be square-integrable random allele frequencies on a probability space with expectation $\mathbb{E}$. For each edge $e=(a,b)\in E$, set $\Delta_e=p_b-p_a$. Assume $\mathbb{E}[\Delta_e\Delta_{e'}]=0$ for all distinct edges $e,e'\in E$. For any vertices $A,B\in V$, define $f_2(A,B)=\mathbb{E}[(p_A-p_B)^2]$. Then

$$
f_2(Y,X)=f_2(Y,S)+f_2(S,X).
$$

**Proof.** Write $u=p_U$, $y=p_Y$, $s=p_S$, and $x=p_X$. Telescoping the increments gives

$$
\begin{aligned}
y-s &= (y-u)-(s-u) = \sum_{e\in P(U,Y)}\Delta_e-\sum_{e\in P(U,S)}\Delta_e, \\
s-x &= -\sum_{e\in P(S,X)}\Delta_e.
\end{aligned}
$$

The set $P(S,X)$ is disjoint from $P(U,Y)$ because it is contained in $P(U,X)$, and it is disjoint from $P(U,S)$ because the two segments of the path from $U$ to $X$ share no edges. By linearity of expectation and pairwise edge orthogonality, $\mathbb{E}[(y-s)(s-x)]=0$. Expanding the square of $y-x=(y-s)+(s-x)$ and taking expectations therefore gives the identity.

## Depends on

- [f2 statistic](../patterson-s-f-statistics/f2.md)

## Sources

- N. Patterson et al., “Ancient admixture in human history,” Genetics 192 (2012), 1065–1093, <https://doi.org/10.1534/genetics.112.145037>, section “Additivity of F2 along a tree branch,” Figure 1B and the displayed expansion of the squared allele-frequency contrast immediately following the additivity identity.
