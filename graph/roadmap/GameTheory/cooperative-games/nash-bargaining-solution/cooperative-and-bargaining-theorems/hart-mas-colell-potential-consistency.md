# Hart-Mas-Colell potential and consistency of the Shapley value

Hart and Mas-Colell showed that TU games admit a unique potential whose marginal contributions always sum to the worth of the grand coalition, that these marginal contributions are the Shapley value, and that the Shapley value is characterized by a reduced-game consistency.

**Setting.** Games are pairs $(N,v)$ with $N$ a finite subset of a fixed universe and $v:2^N\to\mathbb{R}$, $v(\emptyset)=0$; $(\emptyset,v)$ is the empty game. A function $P$ on games is a potential if $P(\emptyset,v)=0$ and, for every game,

$$
\sum_{i\in N}D^iP(N,v)=v(N),\qquad D^iP(N,v)=P(N,v)-P(N\setminus\{i\},v|_{N\setminus\{i\}}).
$$

For a value $\varphi$, a game $(N,v)$ and nonempty $T\subseteq N$, the reduced game $(T,v^\varphi_T)$ is $v^\varphi_T(S)=v(S\cup T^c)-\sum_{i\in T^c}\varphi_i(S\cup T^c,v|_{S\cup T^c})$ for $S\subseteq T$, where $T^c=N\setminus T$. The value is consistent if $\varphi_j(T,v^\varphi_T)=\varphi_j(N,v)$ for all such $T$ and $j\in T$, and standard for two-player games if $\varphi_i(\{i,j\},v)=v(\{i\})+\frac{1}{2}\bigl(v(\{i,j\})-v(\{i\})-v(\{j\})\bigr)$.

**Theorem (Hart and Mas-Colell 1989).**

- There is a unique potential $P$, given by $P(N,v)=\sum_{\emptyset\ne S\subseteq N}\frac{(|S|-1)!\,(|N|-|S|)!}{|N|!}v(S)$ for $N\ne\emptyset$, and $D^iP(N,v)=\mathrm{Sh}_i(N,v)$ for every game and every $i\in N$.
- The Shapley value is the unique value that is consistent and standard for two-player games.

## Depends on

None.

## Proof depends on

None.

## Expansion

- The defining identity is a recursion $|N|P(N,v)=v(N)+\sum_i P(N\setminus\{i\},v)$ that determines $P$ uniquely; induction verifies the closed formula.
- Show $D^iP$ is efficient, symmetric, additive and null on null players, hence equals the Shapley value.
- Consistency of the Shapley value follows from the potential, since the reduced game's potential is a translate of the original one.
- Uniqueness: by induction on $|N|$, consistency reduces to two-player games where standardness pins down payoffs.

## Sources

- Hart, S., and Mas-Colell, A. (1989). Potential, value, and consistency. Econometrica 57, 589-614. [doi:10.2307/1911054](https://doi.org/10.2307/1911054)
