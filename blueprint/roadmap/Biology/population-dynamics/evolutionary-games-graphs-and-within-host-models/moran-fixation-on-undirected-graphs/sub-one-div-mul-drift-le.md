# Drift of the degree potential in the birth-death Moran process for `r ≥ 1`

Let `G` be a
finite simple graph on a nonempty vertex set `V` of `n` vertices, and let mutants have fitness
`r ≥ 1` and residents fitness `1`. For a mutant set `S`, let `φ(S) = ∑_{v ∈ S} 1 / deg v`
(`potential G S`, with 1/0 read as 0), and let `Dr(S, V \ S)` (`drift G S (univ \ S)`) be the sum
of `1 / (deg x · deg y)` over the ordered pairs of adjacent vertices `x ∈ S` and `y ∉ S`. Then, for
the transition matrix `P = BirthDeathMoran.transitionMatrix G (fun _ => r) (fun _ => 1)`, the
expected change of `φ` in one step from `S` is at least `(r - 1) / (r n)` times the drift:
`(r - 1) / (r n) · Dr(S, V \ S) ≤ ∑_T P(S, T) φ(T) - φ(S)`.

## Sources

- L. A. Goldberg, J. Lapinskas and D. Richerby, "Phase transitions of the Moran process and algorithmic consequences", Random Structures Algorithms 56 (2020) 597–647, arXiv:1804.02293v4, Lemma 8. The source's version: the same bound for `r > 1` on a connected graph with at least two vertices. The statement for `r ≥ 1` on every graph with a nonempty vertex set is derived here.
