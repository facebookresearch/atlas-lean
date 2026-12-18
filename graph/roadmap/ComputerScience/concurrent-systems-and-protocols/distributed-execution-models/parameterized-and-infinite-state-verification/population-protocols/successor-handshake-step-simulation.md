# A successor handshake simulates one original protocol step

Let $\mathcal P$ have state set $Q$ and belong to $\mathrm{PP}[\{+1\}]$, where the relation $+1$ permits the ordered pair of positions $(i,j)$ exactly when $j=i+1$. Construct $\mathcal P'$ with the same initial states, retaining the original states, opinions and always-true rules. For each successor rule $\delta=(a,b)\xrightarrow{+1}(c,d)$, introduce states $A_\delta$ and $B_\delta$ with opinions $O(a)$ and $O(b)$, respectively. All marker states are distinct from each other and from $Q$. Replace $\delta$ by these four successor rules:

$$
\begin{aligned}
(a,b)&\xrightarrow{+1}(A_\delta,b), & (A_\delta,b)&\xrightarrow{+1}(A_\delta,B_\delta),\\
(A_\delta,B_\delta)&\xrightarrow{+1}(c,B_\delta), & (c,B_\delta)&\xrightarrow{+1}(c,d).
\end{aligned}
$$

Also include $(A_\delta,x)\xrightarrow{+1}(a,x)$ for every enlarged state $x\ne B_\delta$ and $(y,B_\delta)\xrightarrow{+1}(y,d)$ for every enlarged state $y\ne A_\delta$. For any two nonempty words $u,v$ over $Q$, if $\mathcal P$ takes $u$ to $v$ in one rule application, then $\mathcal P'$ can reach $v$ from $u$.

## Depends on

- [Population protocols over ordered agents](ordered-population-protocol.md)

## Proof depends on

None.

## Sources

- Michael Blondin, Michaël Cadilhac, Benjamin Courchesne, Lucie Guillou, Corto Mascle and Isa Vialard, "Population Protocols over Ordered Agents", ICALP 2026, doi:10.4230/LIPIcs.ICALP.2026.167, arXiv:2605.09937v1, Appendix A.8, Claim 42 and the construction preceding it, p. 29.
