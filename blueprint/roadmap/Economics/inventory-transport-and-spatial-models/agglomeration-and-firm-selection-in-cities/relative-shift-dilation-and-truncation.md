# Relative shift, dilation and truncation of two productivity distributions

Let $\tilde F$ be a distribution function on $\mathbb R$. For a dilation factor $D > 0$, a shift $A \in \mathbb R$ and a truncated share $S \in [0, 1)$ write $T_{D,A,S}\tilde F$ for the distribution obtained from $\tilde F$ by dilating by $D$, shifting rightward by $A$ and left-truncating a share $S$ of its values:

$$T_{D,A,S}\tilde F(\varphi) = \max\Bigl\{0, \frac{\tilde F\bigl((\varphi - A)/D\bigr) - S}{1 - S}\Bigr\}.$$

Let $F_i = T_{D_i, A_i, S_i}\tilde F$ and $F_j = T_{D_j, A_j, S_j}\tilde F$ with $D_i, D_j > 0$, $A_i, A_j \in \mathbb R$ and $S_i, S_j \in [0, 1)$, and put

$$D = \frac{D_i}{D_j}, \qquad A = A_i - D A_j, \qquad S = \frac{S_i - S_j}{1 - S_j}.$$

**Theorem.**

1. If $S_i \ge S_j$, then $F_i = T_{D, A, S} F_j$, that is, $F_i(\varphi) = \max\bigl\{0$, $\bigl(F_j((\varphi - A)/D) - S\bigr)/(1 - S)\bigr\}$ for all $\varphi$.
2. If $S_i < S_j$, then $F_j = T_{1/D,\, -A/D,\, -S/(1-S)} F_i$, that is, $F_j(\varphi) = \max\Bigl\{0$, $\dfrac{F_i(D\varphi + A) - \frac{-S}{1-S}}{1 - \frac{-S}{1-S}}\Bigr\}$ for all $\varphi$.

So the relative transformation between two such distributions is again a shift, a dilation and a left truncation, identified without knowing $\tilde F$; only $A$, $D$ and $S$, not the city-level parameters, are recovered.

**Proof of part 1.** Since $D D_j = D_i$ and $A + D A_j = A_i$, $((\varphi - A)/D - A_j)/D_j = (\varphi - A_i)/D_i$; write $u = \tilde F((\varphi - A_i)/D_i)$. If $u \ge S_j$, then $F_j((\varphi - A)/D) = (u - S_j)/(1 - S_j)$ and, as $1 - S = (1 - S_i)/(1 - S_j)$, $\bigl(F_j((\varphi - A)/D) - S\bigr)/(1 - S) = (u - S_i)/(1 - S_i)$. If $u < S_j \le S_i$, both sides are $0$. Part 2 is part 1 with $i$ and $j$ exchanged.

## Depends on

No page: the statement is self-contained.

## Proof depends on

No page: the proof is the substitution shown above.

## Sources

- P.-P. Combes, G. Duranton, L. Gobillon, D. Puga and S. Roux, "The productivity advantages of large cities: distinguishing agglomeration from firm selection", *Econometrica* 80(6):2543–2594, 2012, <https://doi.org/10.3982/ECTA8442>: Section 2, the distribution (13) of log productivity, and Section 3, Lemma 1 with equations (14)–(15) (proof in the paper's Appendix C). The source states part 1 for $S_i > S_j$; the page states it for $S_i \ge S_j$, the case $S_i = S_j$ (where $S = 0$) being covered by the same computation, given in full above. (Read in the published version.)
