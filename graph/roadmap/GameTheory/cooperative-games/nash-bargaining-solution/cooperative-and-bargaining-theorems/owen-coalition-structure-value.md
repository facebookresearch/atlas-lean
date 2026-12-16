# Owen value for games with a priori unions

Owen extended the Shapley value to games whose players are organized in a priori unions: unions first bargain as single players, then members divide their union's share, and five axioms single out this two-level value.

**Setting.** Fix a finite player set $N$ and a partition $\mathcal{P}=\{P_1,\dots,P_m\}$ of $N$ into nonempty unions, $M=\{1,\dots,m\}$. For a TU game $v$ on $N$, the quotient game $v^{\mathcal{P}}$ on $M$ is $v^{\mathcal{P}}(R)=v\bigl(\bigcup_{k\in R}P_k\bigr)$. A value with unions is a map $\varphi(v,\mathcal{P})\in\mathbb{R}^N$. The axioms are: efficiency ($\sum_i\varphi_i=v(N)$); additivity in $v$; the null player property ($\varphi_i=0$ if $v(S\cup\{i\})=v(S)$ for all $S$); symmetry within unions (symmetric players of the same union receive equal payoffs); and symmetry in the quotient game (if unions $k,l$ are symmetric in $v^{\mathcal{P}}$, then $\sum_{i\in P_k}\varphi_i=\sum_{i\in P_l}\varphi_i$).

**Theorem (Owen 1977).** There is exactly one value with unions satisfying these five axioms. For $i\in P_k$, with $p_k=|P_k|$ and $Q_R=\bigcup_{l\in R}P_l$, it is

$$
\varphi_i(v,\mathcal{P})=\sum_{R\subseteq M\setminus\{k\}}\sum_{T\subseteq P_k\setminus\{i\}}\frac{|R|!\,(m-|R|-1)!}{m!}\cdot\frac{|T|!\,(p_k-|T|-1)!}{p_k!}\bigl(v(Q_R\cup T\cup\{i\})-v(Q_R\cup T)\bigr).
$$

**Conventions.** Each union's total equals its Shapley value in the quotient game. With the trivial structures $\mathcal{P}=\{N\}$ or all singletons, the Owen value is the Shapley value.

## Depends on

None.

## Proof depends on

None.

## Expansion

- The formula averages marginal contributions over orders in which unions arrive in random order and members of each union arrive consecutively; this yields all five axioms.
- By additivity it suffices to treat scaled unanimity games $c\,u_T$; null players get zero, symmetry in the quotient game splits $c$ equally among unions meeting $T$, and symmetry within unions splits each union's share equally among its members in $T$.

## Sources

- Owen, G. (1977). Values of games with a priori unions. In R. Henn and O. Moeschlin (eds.), Mathematical Economics and Game Theory, Lecture Notes in Economics and Mathematical Systems 141, Springer, 76-88. [doi:10.1007/978-3-642-45494-3_7](https://doi.org/10.1007/978-3-642-45494-3_7)
