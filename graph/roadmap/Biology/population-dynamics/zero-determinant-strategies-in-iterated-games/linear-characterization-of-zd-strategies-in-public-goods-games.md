# Linear characterization of ZD strategies in public goods games

Consider the iterated linear public goods game with $n\ge 3$ players, contribution $c>0$ and multiplication factor $1 < r < n$. When $j$ other players cooperate, the payoffs for cooperation and defection are $a_j=rc(j+1)/n-c$ and $b_j=rcj/n$, respectively. A memory-one strategy specifies the probability $p_{S,j}\in[0,1]$ of cooperating after playing $S$ in a round with $j$ cooperating co-players. Here $S$ is either cooperation ($C$, true) or defection ($D$, false), and only the entries with $j=0,\ldots,n-1$ are used.

The strategy is a [zero-determinant (ZD) strategy](zero-determinant-strategies-in-multiplayer-social-dilemmas.md) if and only if it satisfies both sets of equalities

$$
p_{S,j+1}-p_{S,j}=p_{S,j}-p_{S,j-1}
\qquad(S\in\{C,D\},\ 1\le j\le n-2),
$$

$$
p_{C,j+1}-p_{D,j+1}=p_{C,j}-p_{D,j}
\qquad(0\le j\le n-2)
$$

and is not the strategy that repeats its own last action, $p_{C,j}=1$ and $p_{D,j}=0$ for every $j$.

For real entries the two difference conditions are equivalent to $p_{S,j}=p_{S,0}+jd$ for some common slope $d$. These arrays form a three-dimensional linear subspace of $\mathbb R^{2n}$. The ZD strategies are its intersection with the probability cube $[0,1]^{2n}$ minus the repeat strategy.

For a ZD strategy with real parameters $l$ (baseline), $s$ (slope) and $\phi\ne 0$ (convergence factor), put $u=\phi$ and $v=\phi(1-s)$. Then $p_{D,0}=vl$ and

$$
p_{C,0}-p_{D,0}=1+c\left[v\left(1-\frac rn\right)-u\right],\qquad
d=p_{C,1}-p_{C,0}=c\left(\frac{u}{n-1}-\frac{vr}{n}\right).
$$

For any probability array satisfying the two difference conditions, this system has a unique solution $(u,v)$. For that pair, the array admits ZD parameters if and only if both $u\ne 0$ and $(v=0\Rightarrow p_{D,0}=0)$ hold. The second condition is automatic in the probability cube, so only $u\ne 0$ needs to be tested.

Every ZD strategy with baseline $0$ has $p_{D,0}=0$, and every one with baseline $rc-c$ has $p_{C,n-1}=1$.

For $n=3$, a reactive strategy has $p_{C,j}=p_{D,j}=p_j$. In the order $(p_2,p_1,p_0)$ it is ZD exactly when $p_2-p_1=p_1-p_0$. This plane cuts the cube $[0,1]^3$ in the convex hull of ALLD $(0,0,0)$, proportional Tit-for-Tat $(1,\tfrac12,0)$, ALLC $(1,1,1)$ and anti-Tit-for-Tat $(0,\tfrac12,1)$.

- Within this slice, $p_0=0$ describes exactly the segment from ALLD to proportional Tit-for-Tat. Extortionate strategies, with baseline $0$ and $0 < s < 1$, lie on this segment.
- Within this slice, $p_2=1$ describes exactly the segment from proportional Tit-for-Tat to ALLC. Generous strategies, with baseline $rc-c$ and $0 < s < 1$, lie on this segment.

More generally, for $n\ge 2$ and arbitrary real $r,c$, the necessary identities for ZD parameters, the common-slope description, the dimension counts and the baseline implications still hold. The system has a unique solution with the stated parameter test whenever $c\ne 0$ and $r\ne 1$. The characterization excluding repeat holds for $c\ne 0$ and $1 < r < n$, including the reactive characterization when $n=3$.

## Sources

C. Hilbe, B. Wu, A. Traulsen and M. A. Nowak, [*Evolutionary performance of zero-determinant strategies in multiplayer games*](https://doi.org/10.1016/j.jtbi.2015.03.032), Journal of Theoretical Biology 374 (2015), 115–124, PMC4425415, §2.2, Eq. (5) and Fig. 2, and Appendix A.3, Proposition 1 and Eqs. (19)–(25) (not read; unverified). The treatment of the exceptional parameters and the general baseline implications are derived here.
