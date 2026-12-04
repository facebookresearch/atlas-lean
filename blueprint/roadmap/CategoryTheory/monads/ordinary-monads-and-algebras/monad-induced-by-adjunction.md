# The monad induced by an ordinary adjunction

An adjunction $L:\mathcal C\rightleftarrows\mathcal D:R$ induces a monad $T=R\circ L$ on $\mathcal C$. Its unit is the adjunction unit and its multiplication at $X$ is $R(\varepsilon_{LX}):RLRLX\to RLX$. The native construction includes the monad laws proved from naturality and the adjunction triangle identities.

## Sources

- The mathlib Community, mathlib4 at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [fixed source](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Monad/Adjunction.lean), CategoryTheory.Adjunction.toMonad, lines 44–58.
