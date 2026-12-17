# Existence of index pairs

Every isolated invariant set of a flow has an index pair.

Let $\varphi : \mathbb{R} \times \mathbb{R}^n \to \mathbb{R}^n$ be a flow and let $S$ be an isolated invariant set of $\varphi$ ([Isolating neighborhood and isolated invariant set](isolating-neighborhood.md)).

**Theorem (Conley).** There is an index pair $(N,L)$ for $S$ in the sense of [Index pair for an isolated invariant set of a flow](index-pair.md). More precisely, if $N'$ is an isolating neighborhood with $S = \mathrm{Inv}(N',\varphi)$ and $U$ is a neighborhood of $S$ in $\mathbb{R}^n$, then there is an index pair $(N,L)$ for $S$ with $L \subseteq N \subseteq N'$, both $N$ and $L$ positively invariant in $N'$, and $\operatorname{cl}(N \setminus L) \subseteq U$.

## Remarks

The source's claims beyond the statement above. Moeckel (§2, p. 236) notes that in practice index pairs are often found with Lyapunov functions, that index pairs grew out of Conley and Easton's isolating blocks, and that *regular* index pairs, for which the time an orbit needs to reach the exit set depends continuously on its starting point, always exist, crediting this to Salamon.

## Depends on

- [Isolating neighborhood and isolated invariant set](isolating-neighborhood.md)
- [Index pair for an isolated invariant set of a flow](index-pair.md)

## Proof depends on

None.

## Sources

- D. Salamon, "Connected simple systems and the Conley index of isolated invariant sets", Transactions of the American Mathematical Society 291 (1985), no. 1, 1–41, §4.1, Theorem 4.3, p. 15 (existence of index pairs inside a given isolating neighborhood, with positively invariant sets and the difference close to $S$) and Definition 5.1, p. 20 (regular index pairs), <https://people.math.ethz.ch/~salamon/PREPRINTS/conleyindex85.pdf>.
- R. Moeckel, "Morse decompositions and connection matrices", Ergodic Theory and Dynamical Systems 8* (1988), 227–249, §2, p. 236 (every isolated invariant set has index pairs, credited to Conley's CBMS monograph; regular index pairs), <https://doi.org/10.1017/S0143385700009445>.
