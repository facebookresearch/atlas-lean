# Parameters of the SAIR activation–migration game

For a type `Z` of zones and a largest
activation degree `aMax` (activation degrees `a ∈ {0, …, aMax}`, as `Fin (aMax + 1)`):
* the per-contact infection probabilities `β_A, β_I ∈ [0, 1]` from asymptomatic and symptomatic
  contacts;
* the numbers `δ^I_A, δ^U_A ≥ 0` with `δ^I_A + δ^U_A ≤ 1`, for an asymptomatic agent showing
  symptoms and recovering unknowingly, and `δ^R_I, δ^R_U ∈ [0, 1]`, for a symptomatic agent
  recovering and an unknowingly recovered agent learning of its recovery;
* the fictitious activity `ε > 0`;
* the social benefit `o[a]`, the lockdown cost `c[s, z, a]`, the migration cost `c_mig` and the
  cost `c_dis` of illness, any real numbers;
* the discount factor `α ∈ [0, 1)`.

The source also takes `δ^I_A > 0`, `δ^R_I > 0`, `o ≥ 0` non-decreasing with `o[0] = 0`,
`c ≥ 0` non-decreasing in `a` with `c[I, z, a] ≥ c[S, z, a] = c[A, z, a] = c[U, z, a] ≥
c[R, z, a]`, and `c_mig ≥ 0`; these are not fields of the structure.

## Sources

- E. Elokda, S. Bolognani, A. R. Hota, "A Dynamic Population Model of Strategic Interaction and Migration under Epidemic Risk", arXiv:2109.03182 (2021), Section II.C (`β_A`, `β_I`, the `δ`s and `ε`), Section II.D (`o`, `c`, `c_mig`, `c_dis`) and Section II.E (`α ∈ [0, 1)`).
