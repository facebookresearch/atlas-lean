# Classical risk process from claim epochs

Let $T_0,T_1,\ldots$ be independent exponential waiting times of rate $\lambda>0$. Write $S_0=0$ and $S_n=\sum_{i=0}^{n-1}T_i$ for $n\ge 1$, and let $N_t=\#\{n\ge 1:S_n\le t\}$ for $t\ge 0$. The count includes the arrival at its epoch. Let $X_1,X_2,\ldots$ be independent identically distributed nonnegative claim sizes, independent of the entire waiting-time sequence. Claim $X_n$ is paid at $S_n$.

For initial capital $u\ge 0$ and premium rate $c>0$, the classical risk reserve and its ultimate ruin probability are

$$U_t=u+ct-\sum_{i=1}^{N_t}X_i,\qquad \psi(u)=\Pr\{U_t<0\text{ for some }t\ge 0\}.$$

An empty claim sum is zero. In particular, initial capital zero does not itself count as ruin.

## Depends on

- [Counting process of interarrival times](../../Probability/point-processes/poisson-processes/count.md): the inclusive count and the arrival epochs.
- [Exponential interarrivals give a Poisson process](../../Probability/point-processes/poisson-processes/is-poisson-process-count.md): the count has rate $\lambda$.
- [Compound-Poisson insurance reserve](ruin-and-dividend-theory/reserve.md): the reserve formula, with its claims indexed from zero rather than one.

## Sources

- R. Kaas, M. Goovaerts, J. Dhaene and M. Denuit, *Modern Actuarial Risk Theory*, Springer; [author recap of Chapters 1–6](https://www1feb-uva.nl/ke/act/people/kaas/Recap123456.pdf), entries “Classical ruin process” and “Ruin probability”.
