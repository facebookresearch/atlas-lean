# Single-minded bidders and combinatorial auction mechanisms

Let $G$ be a finite set of goods and $I$ a finite set of participating bidders. Bidder $i$ has a true type $(T_i,v_i)$ with $\varnothing\ne T_i\subseteq G$ and $v_i\in\mathbb R_{\ge0}$. Its value for an award $A$ is $v_i$ if $T_i\subseteq A$, and zero otherwise. A report $(S_i,b_i)$ belongs to the same domain; the report need not be true.

A deterministic **exact allocation** chooses winners $W\subseteq I$ whose reported requests are pairwise disjoint. It awards $S_i$ to $i\in W$ and $\varnothing$ to $i\notin W$. Losers pay zero. With payment $p_i$ and actual award $A_i$, utility is $v_i\mathbf1_{T_i\subseteq A_i}-p_i$. A winner whose reported request omits a good of $T_i$ receives an award of true value zero, so its utility is $-p_i$.

Fix bidder $i$ and all other reports. Write $D(S)=\{b\ge0:i\text{ wins on }(S,b)\}$. **Strict-value monotonicity** means that if $b\in D(S)$, $\varnothing\ne S'\subseteq S$, and $b'>b$, then $b'\in D(S')$. This includes $S'=S$; no choice at equal bids on two different requests is prescribed. If $D(S)$ is nonempty, its **critical value** is $\inf D(S)$. The infimum need not itself win. If $D(S)$ is empty there is no winning price to charge.

## Expansion

Statement prerequisites:

- [Quasilinear utility](../the-taxation-principle/quasilinear-utility.md)

## Sources

- L. Blumrosen and N. Nisan, “Combinatorial Auctions”, in [*Algorithmic Game Theory*](https://www.cambridge.org/core/books/algorithmic-game-theory/0092C07CA8B724E1B1BE2238DDD66B38), Cambridge University Press, 2007, §11.2, Definitions 11.3, 11.4 and 11.7; Lemma 11.9.
- D. Lehmann, L. I. O’Callaghan and Y. Shoham, “Truth revelation in approximately efficient combinatorial auctions”, *Journal of the ACM* 49(5), 2002, §§5 and 9 (exactness, participation and critical values).
