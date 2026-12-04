# The point evaluations form a Schwartz family in the compact dual

The map x↦delta_x into S(R^d)′_c is smooth, with alpha derivative phi↦partial^alpha phi(x); for every compact K⊆S and every N,alpha, $(1+|x|)^N sup_{phi∈K}|partial^alpha$ phi(x)| is bounded in x.

## Proof sketch

Compact Schwartz sets are bounded in every defining weighted derivative seminorm. These bounds give the rapid-decay estimate and uniform Taylor remainders for every compact test family, proving the asserted compact-dual derivatives.

## Depends on

- [The native Schwartz function space and its defining topology](../../schwartz-function-space.md)
- [The bounded-convergence operator topology](../../../../banach-spaces/duality-and-weak-topologies/locally-convex-spaces/theory/duality/bounded-convergence-operator-space.md)

## Proof depends on

- [Schwartz space is Fréchet](../nuclearity-and-completeness/schwartz-space-frechet.md)

## Sources

- Alexandre Grothendieck, Produits tensoriels topologiques et espaces nucléaires, Memoirs of the American Mathematical Society16 (1955), fourth printing1966 — [source edition](https://webusers.imj-prg.fr/~leila.schneps/grothendieckcircle/PTT.pdf), ChapterII §3.3,example3,p.82,Schwartz vectorization.
- The mathlib Community, mathlib4 at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [source edition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Distribution/SchwartzSpace/Basic.lean), SchwartzMap defining weighted derivative seminorms.
