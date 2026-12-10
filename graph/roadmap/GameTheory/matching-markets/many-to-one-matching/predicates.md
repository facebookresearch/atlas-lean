# Predicates

The refugee-matching predicates for finite families `F`, localities `L` with null locality
`nullLoc`, and dimensions `D`, where family `f` has size $\mathrm{size}\,f\,d$ and locality `ℓ` has
capacity $\mathrm{cap}\,\ell\,d$ in dimension `d`, and $\mathrm{endow} : F \to L$ is the endowment;
the locality priorities `prio` enter no predicate. Their defining conditions:
- `CanAccommodate ℓ G` iff `∀ d, ((∑ g ∈ G, size g d : ℕ) : WithTop ℕ) ≤ cap ℓ d`:
  summed sizes are at most the capacities in every dimension.
- `CanAccommodateAlongside ℓ f G` iff `CanAccommodate ℓ (insert f G)`.
- `IsMatching μ` iff every locality accommodates its assigned set:
  `∀ ℓ, CanAccommodate ℓ (assigned μ ℓ)`.
- `IsPreferenceProfile pref` iff every `pref f` is a strict order ranking `nullLoc` last:
  `∀ f, IsStrictOrder L (pref f) ∧ (∀ ℓ, ℓ ≠ nullLoc → pref f ℓ nullLoc)`.
- `ParetoDominates pref μ μ'` iff `μ` is weakly preferred everywhere and strictly
  somewhere: `(∀ f, IsWeakPref (pref f) (μ f) (μ' f)) ∧ (∃ f, pref f (μ f) (μ' f))`.
- `ParetoWeak pref μ μ'` iff `ParetoDominates pref μ μ' ∨ μ = μ'`.
- `IsMechanism φ` iff `φ` maps valid profiles to matchings:
  `∀ pref, IsPreferenceProfile pref → IsMatching (φ pref)`.
- `IsStrategyProof φ` iff `IsMechanism φ` and no single-family valid misreport helps:
  for every valid `pref`, every family `f`, and every misreport `mis` with
  `IsStrictOrder L mis ∧ (∀ ℓ, ℓ ≠ nullLoc → mis ℓ nullLoc)`,
  `¬ pref f (φ (fun g => if g = f then mis else pref g) f) (φ pref f)`.
- `IsIndividuallyRational pref μ` iff `IsMatching μ ∧ ParetoWeak pref μ endow`.
- `IsParetoImprovingChain pref μ n fams locs` iff `0 < n`, `Function.Injective fams`,
  `Function.Injective locs`, and the three chain conditions: (1)
  `pref (fams i₀) (locs i₀) (μ (fams i₀))` whenever `i₀.val = 0`; (2) whenever
  `j.val = i.val + 1`, `CanAccommodateAlongside (locs i) (fams i)
  ((assigned μ (locs i)).erase (fams j)) ∧ pref (fams j) (locs j) (locs i) ∧
  μ (fams j) = locs i`; (3) whenever `ilast.val + 1 = n` and `ifirst.val = 0`,
  `CanAccommodateAlongside (locs ilast) (fams ilast)
  ((assigned μ (locs ilast)).erase (fams ifirst))`.
- `IsChainEfficient pref μ` iff `IsMatching μ` and there is no Pareto-improving chain:
  `IsMatching μ ∧ ¬ ∃ n fams locs, IsParetoImprovingChain pref μ n fams locs`.
- `IsMechanismIR φ` iff `IsMechanism φ` and
  `∀ pref, IsPreferenceProfile pref → IsIndividuallyRational pref (φ pref)`.
- `IsMechanismChainEfficient φ` iff `IsMechanism φ` and
  `∀ pref, IsPreferenceProfile pref → IsChainEfficient pref (φ pref)`.
