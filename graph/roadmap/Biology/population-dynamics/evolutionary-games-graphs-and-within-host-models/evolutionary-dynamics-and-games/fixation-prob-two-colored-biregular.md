# Birth-death fixation formula on properly two-colored biregular graphs

**Birth-death fixation formula on properly two-colored biregular graphs** (Kaveh, McAvoy,
Chatterjee and Nowak 2020, Theorem 1). Let `G` be a connected finite simple graph on `N` nodes with
a proper coloring `c` by green and red (adjacent nodes have different colors), `N_G` green and
`N_R` red nodes, every green node of degree `k_G` and every red node of degree `k_R`. A type `A` of
fitness `a_G` on green and `a_R` on red nodes and a type `B` of fitness `b_G` and `b_R`, all
positive, evolve by the birth-death Moran process (`BirthDeathMoran.transitionMatrix`: an
individual is chosen to reproduce with probability proportional to its fitness, and its offspring
replaces a uniformly random neighbour). Let
`ζ_G = b_R (a_R k_G + b_G k_R) / (a_R (a_G k_R + b_R k_G))` and
`ζ_R = b_G (a_G k_R + b_R k_G) / (a_G (a_R k_G + b_G k_R))`, with Lean's convention `x / 0 = 0`
(their denominators vanish only when `k_G = k_R = 0`, which happens only on the graph with one
node), and let `ρ_A` and `ρ_B` be the fixation probabilities (`BirthDeathMoran.fixationProb`) of a
single `A` placed at a uniformly random node among `B` and of a single `B` placed at a uniformly
random node among `A`. Then:

1. counting edges, `N_G k_G = N_R k_R`;
2. if `a_G a_R ≠ b_G b_R`, then
   `ρ_A = (1 - (N_G ζ_G + N_R ζ_R) / N) / (1 - ζ_G ^ N_G * ζ_R ^ N_R)`;
3. if `a_G a_R = b_G b_R`, then `ρ_A = 1 / N`;
4. `ρ_B` is given by items 2 and 3 with the roles of `(a_G, a_R)` and `(b_G, b_R)` exchanged;
5. `ρ_A` and `ρ_B` depend on the graph only through `(N_G, N_R, k_G, k_R)`:
   `ρ_A = F(a_G, a_R, b_G, b_R)` and `ρ_B = F(b_G, b_R, a_G, a_R)` (`biregularFixation`), where
   `F(x_G, x_R, y_G, y_R)` is the right-hand side of item 2, with `N_G + N_R` for `N` and
   `(x_G, x_R, y_G, y_R)` in place of `(a_G, a_R, b_G, b_R)`, when `x_G x_R ≠ y_G y_R`, and
   `1 / (N_G + N_R)` otherwise. So, applied to two graphs as above with the same `N_G`, `N_R`,
   `k_G` and `k_R`, the theorem gives them the same `ρ_A` and the same `ρ_B`;
6. if `k_G = k_R` (`G` is regular) and `G` has at least two nodes, then `N_G = N_R`, and `G` has
   the same `ρ_A` and `ρ_B` as the complete bipartite graph `K_{N/2,N/2}` with its first part
   green and its second part red, whatever the degree.

## Sources

- K. Kaveh, A. McAvoy, K. Chatterjee and M. A. Nowak, "The Moran process on 2-chromatic graphs", PLoS Comput. Biol. 16 (2020) e1008402: Eq. (1) (the color-to-fitness matrix), Theorem 1 and Eq. (2) (item 2), Remark 1 (item 1), and the Appendix: Eqs. (11)–(24) (the proof), the two sentences after Eq. (24) (item 4, by swapping the roles of `A` and `B`, and item 6), and the end of the proof of Theorem 2 (item 3: `ρ_A = 1/N` exactly when `a_G a_R = b_G b_R`, which the source obtains from Eq. (26) by Rolle's theorem). In the `N_R` term of the numerator of its Eq. (3) for `ρ_B`, the source prints the denominator `b_G (a_R k_G + a_G k_R)` where the exchange gives `b_G (b_R k_G + a_G k_R)`; the same factor in the denominator of Eq. (3) is printed correctly. Derived here: item 5, read off from items 2 and 3; the proof of item 3, from a martingale that is linear in the state, as the formula of item 2 reads `0 / 0` in that case; and the restriction of item 6 to graphs with at least two nodes, as the graph with one node is regular with `N_G ≠ N_R`.
