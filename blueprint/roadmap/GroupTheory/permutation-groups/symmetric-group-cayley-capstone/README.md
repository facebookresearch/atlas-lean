# Symmetric group Cayley metrics and $S_4$ worked capstone

Contrasting the adjacent-transposition (Coxeter) metric and the all-transpositions (Cayley) metric on the symmetric group $S_n$: inversion number equals adjacent-transposition word length with exact diameter $n(n-1)/2$ uniquely attained by the reverse permutation $w_0$, Cayley's formula $n - c(\pi)$ with exact diameter $n - 1$ attained by $n$-cycles, the worked $S_4$ contrast ($6$ vs. $3$) with exact adjacency spectra via Frobenius character ratios and irreducible blocks, and the hypothesis-removal check restricting to even-only $3$-cycles on $S_4$ (disconnection and spectrum).

- [Inversion number of a permutation](permutation-inversion-number.md)
- [Word length in adjacent transpositions equals inversion number](adjacent-transposition-length-equals-inversion-number.md)
- [Exact diameter of the symmetric group under adjacent transpositions](adjacent-transposition-cayley-diameter.md)
- [Cayley's formula for transposition word length in the symmetric group](cayley-distance-equals-n-minus-cycles.md)
- [Exact diameter of the symmetric group under all transpositions](all-transpositions-cayley-diameter.md)
- [Exact diameter and distance shells of $\mathrm{Cay}(S_4, S_{\mathrm{adj}})$](s4-adjacent-transpositions-cayley-diameter.md)
- [Exact diameter and distance shells of $\mathrm{Cay}(S_4, S_{\mathrm{all}})$](s4-all-transpositions-cayley-diameter.md)
- [Exact adjacency eigenvalues of $\mathrm{Cay}(S_4, S_{\mathrm{all}})$ via Frobenius character ratios](s4-all-transpositions-frobenius-eigenvalues.md)
- [Exact adjacency spectrum of $\mathrm{Cay}(S_4, S_{\mathrm{adj}})$](s4-adjacent-transpositions-exact-spectrum.md)
- [Even-only $3$-cycles disconnect $\mathrm{Cay}(S_4, S)$ into two components of infinite diameter](s4-three-cycles-disconnection-infinite-diameter.md)
- [Exact adjacency spectrum of $\mathrm{Cay}(S_4, S_{3\text{-cyc}})$ via Frobenius character ratios](s4-three-cycles-cayley-spectrum.md)

## Related topics

- [Permutation sorting diameters](../permutation-sorting-diameters/README.md): pancake, burnt pancake, LRX cycle-plus-transposition, and Rubik's cube Cayley diameters.
- [Symmetric and alternating groups](../symmetric-groups/README.md): cycle types, conjugacy classes, alternating groups, and simplicity of $A_n$.
- [Random walks on finite groups](../../../Probability/random-walks/random-walks-on-finite-groups/README.md): Fourier transform of the random-transposition measure and Diaconis–Shahshahani cutoff.

## In Mathlib

- [Transpositions generate the symmetric group](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/Perm/Sign.lean#L121 "Equiv.Perm.closure_isSwap")
- [Adjacent transpositions generate the symmetric group on Fin n](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/Perm/Sign.lean#L125 "Equiv.Perm.mclosure_swap_castSucc_succ")
- [Three-cycles generate the alternating group](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/SpecificGroups/Alternating.lean#L203 "Equiv.Perm.closure_three_cycles_eq_alternating")
- [Abstract Coxeter length function](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/Coxeter/Length.lean#L73 "CoxeterSystem.length")
