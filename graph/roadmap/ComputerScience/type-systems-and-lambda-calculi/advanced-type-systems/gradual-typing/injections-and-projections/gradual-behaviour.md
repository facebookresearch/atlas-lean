# Gradual behaviour of two terms

For a term $M$ and a natural number $k$, including zero, write

- $P_k(M)$ if $M\longrightarrow^k N$ for some term $N$;
- $M\Downarrow$ if $M\longrightarrow^* V$ for some value $V$;
- $M\Uparrow$ if $P_k(M)$ holds for every $k$;
- $E(M)$ if $M\longrightarrow^*\mathrm{blame}$.

The predicate $\mathrm{gradual}(M,M')$ on two terms is the conjunction of five implications:

1. $M'\Downarrow$ implies $M\Downarrow$.
2. $M'\Uparrow$ implies $M\Uparrow$.
3. $M\Downarrow$ implies $M'\Downarrow$ or $E(M')$.
4. $M\Uparrow$ implies that for every $k$ there is a finite reduction from $M'$ whose length is $k$ or whose endpoint is $\mathrm{blame}$.
5. $E(M)$ implies $E(M')$.

In clause 4 the choice is inside the quantifier over $k$; the reduction ending in blame has no length bound.

## Depends on

- [The cast calculus with injections and projections](calculus.md)

## Proof depends on

None.

## Sources

- J. G. Siek, [*Gradual Guarantee via Step-Indexed Logical Relations in Agda*](https://arxiv.org/pdf/2412.03125v1), EPTCS 413 (2024), pp. 27–42, doi:10.4204/EPTCS.413.3 (published version, read in the EPTCS copy on arXiv), §2, pp. 30–31, Fig. 1 (observations and the scope of the choice in clause 4), §3, p. 32 (`gradual`).
