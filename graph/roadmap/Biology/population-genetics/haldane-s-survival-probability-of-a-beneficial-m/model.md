# Model

The data of the model of Marrec and Bitbol (2020) of an asexual population of wild-type (`W`)
and mutant (`M`) organisms, in which an organism of type `i` divides at rate `f_i(t) (1 - N / K)`,
with `N` the total population size, and dies at the constant rate `g_i`, the wild type being
described deterministically: a carrying capacity `K > 0`, fitnesses `f_W, f_M ≥ 0` continuous on
`[0, ∞)`, death rates `g_W, g_M ≥ 0`, and the wild-type population size `N_W(t)`, with
`0 < N_W(0) ≤ K`, which solves on `[0, ∞)` the equation `dN_W/dt = [f_W(t) (1 - N_W/K) - g_W] N_W`
(Marrec–Bitbol, Eq. (3)). Starting at or below the carrying capacity keeps `N_W ≤ K`
(`NW_le_K`), so that the division rates are nonnegative (`mutantBirthRate_nonneg`).
