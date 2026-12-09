# Trimming an externally stable farsighted-invariant set gives a stable set

In a marriage market with farsighted and myopic agents, let $\Phi$ be a [farsighted-invariant](improving-paths-compose-on-a-farsighted-invariant-set.md) set of matchings that is externally stable: from every matching outside $\Phi$ there is an improving path into $\Phi$. Run the *trimming algorithm*: while some $\mu, \mu'$ in the current set have $\mu \to \mu'$, remove $\mu$. It stops after finitely many steps, and every outcome, for every choice of the pairs, is a nonempty [myopic-farsighted stable set](myopic-farsighted-improving-paths-and-stable-sets.md).

## Depends on

- [Myopic-farsighted improving paths and stable sets](myopic-farsighted-improving-paths-and-stable-sets.md)
- [Improving paths compose on a farsighted-invariant set](improving-paths-compose-on-a-farsighted-invariant-set.md)

## Proof depends on

None beyond the statement prerequisites.

*Termination and nonemptiness.* Each step removes one matching from a finite set. A step needs two distinct matchings, so the last matching is never removed.

*External stability is kept.* Suppose the current set $T$ is externally stable, and a step removes $\mu$ because $\mu \to \mu'$ with $\mu' \in T$. Every matching $\nu$ outside $T \setminus \{\mu\}$ is either $\mu$, which has $\mu \to \mu'$, or a matching outside $T$ with $\nu \to \rho$ for some $\rho \in T$.

- If $\rho \ne \mu$, then $\rho$ stays in the set.
- If $\rho = \mu$, then $\nu \to \mu \to \mu'$, with $\nu \ne \mu'$ because $\nu$ is outside $T$, and $\mu, \mu'$ give every farsighted agent the same mate because they lie in $\Phi$. By [the composition of improving paths](improving-paths-compose-on-a-farsighted-invariant-set.md), $\nu \to \mu'$.

*Internal stability at the end.* The algorithm stops only when no pair of the current set has an improving path, which is internal stability.

## Sources

- Battal Doğan and Lars Ehlers, "Existence of myopic-farsighted stable sets in matching markets", Econometrica (2026), Section 3.1, the trimming algorithm and the argument following it; read in the authors' accepted manuscript. <https://doi.org/10.3982/ECTA24060>
