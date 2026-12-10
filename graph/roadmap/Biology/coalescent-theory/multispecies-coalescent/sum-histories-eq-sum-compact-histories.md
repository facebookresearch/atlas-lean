# Regrouping the coalescent-history sum by compact histories

**Regrouping the coalescent-history sum by compact histories** (Wu 2016, Lemma 3.1, eqs. (5)–(9)
and the count of compact histories in Section 3.4). Let `T` be a rooted binary species tree in
which each species labels at most one leaf, with the branch lengths
`λ_b = branchLength T leafLength b` (branches are named by their clusters `b`), and `g` a rooted
binary gene tree on `n` sampled lineages, the lineage `a` coming from the species `pop a`. For the
coalescent histories `h` of `g` (`histories`) and their compact histories `ch` (`compact`,
`compactHistories`):

1. A compact history determines the lineage counts: on every branch `b`, the lower and upper
   lineage counts and the number of coalescences of `h` are `u_b(ch)`, `v_b(ch)` and
   `c_b(ch) = u_b(ch) - v_b(ch)` for its compact history `ch` (`lowerOf`, `upperOf`, `coalOf`: the
   sample size on a leaf branch, the sum of the two daughters' upper counts on an internal
   branch, and `1` at the top of the root branch).
2. The coalescent-history sum equals the sum over compact histories:
   `∑_h ∏_b (w_b(h) / d_b(h)) p_{u_b(h) v_b(h)}(λ_b)` is
   `∑_{ch} (∏_b p_{u_b(ch) v_b(ch)}(λ_b) / d_b(ch)) C(ch)`,
   with the products over the branches of `T` and the coalescent coefficient
   `C(ch) = ∏_b c_b(ch)! ∑_{h ∈ H(ch)} ∏_b ∏_{x ∈ C_b(h)} 1 / n_x(h)` (`coalescentCoeff`).
3. The coalescent coefficient is computed by Wu's recurrence over the nodes of `g`:
   `C(ch) = ∏_b c_b(ch)! ∑_b C₂(g, b, c(ch))` (`restrictedCoeff`, `coalCounts`).
4. There are at most `n^(m - 1)` compact histories, `m` the number of branches of `T`.

The left side of 2 is the right side of Wu's eq. (1) (`historyTerm`), with Tavaré's closed form
in the factors `p_{uv}` (`branchProb`); the statements hold for all real branch lengths. That this
sum is the probability of the gene tree topology `g` under the multispecies coalescent (Degnan
and Salter 2005 for one gene per species; Wu 2016, eq. (1), for several) is not derived here, and
neither is the running time of Wu's algorithm: 4 bounds the number of compact histories, not the
cost of enumerating them or of evaluating their coefficients.
