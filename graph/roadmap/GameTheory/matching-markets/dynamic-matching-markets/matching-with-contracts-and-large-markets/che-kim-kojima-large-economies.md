# Stable matching in large economies

With a continuum of workers and finitely many firms whose choices over worker distributions are continuous, stable matchings exist even when firms regard workers as complements.

**Setting.** A finite set $F$ of firms and a compact metrizable space $\Theta$ of worker types with a finite Borel measure $\nu$ describing the worker population. Each type has a strict preference over $F\cup\{\emptyset\}$, and the set of types with a given preference is Borel measurable. A matching assigns to each firm $f$ a measure $\mu_f$ on $\Theta$ with $\sum_f\mu_f\le\nu$. Each firm has a choice function $\mathrm{Ch}_f$ on measures bounded by $\nu$, with $\mathrm{Ch}_f(m)\le m$, derived from preferences over worker distributions. Stability is as in the source: individual rationality for workers and firms, and no firm together with a set of workers who prefer it can block.

**Theorem (Che, Kim and Kojima 2019).** If each firm's choice function is continuous in the weak topology on measures, a stable matching exists. No substitutability is required, so complementarities among workers are allowed.

As a consequence, for finite economies converging to such a continuum economy and every $\varepsilon>0$, all sufficiently large ones admit matchings that are stable up to $\varepsilon$, in the sense of approximation and under the limiting hypotheses of the source.

## Expansion

- Encode matchings as offer profiles in a convex compact subset of a space of measures.
- Define a firm-proposing adjustment map using the choice functions and workers' preferences, and show it is continuous with convex compact values.
- Apply a Kakutani-Fan-Glicksberg fixed-point theorem and show fixed points are stable.
- Approximate finite economies by the continuum to derive approximate stability.

## Depends on

None.

## Proof depends on

None.

## Sources

- [Che, Kim and Kojima, Stable Matching in Large Economies, Econometrica 87 (2019), 65-110](https://doi.org/10.3982/ecta13547)
