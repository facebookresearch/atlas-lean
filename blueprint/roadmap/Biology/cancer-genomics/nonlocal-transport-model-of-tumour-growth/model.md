# Nonlocal tumour–chemotherapy model

The data of the model of Bouhamidi, El Harraki and
Melouani on `[0, T] × ℝᴺ` (`Space N`):

`∂ₜp + div(V[w_p] p) = F(p) - C(d, p)`,   `∂ₜd - div(D(x) ∇d) = Γ(I(t), d)`,
  `p(0) = p₀`, `d(0) = d₀`,   `w_p(t, x) = ∫_Ω K(x, y) p(t, y) dy`,

for the tumour cell density `p` and the drug concentration `d`, with time horizon `T`, maximal
tolerated infusion rate `M_tol` (`Mtol`), domain of nonlocal sensitivity `Ω ⊆ ℝᴺ`, interaction
kernel `K`, velocity profile `V : ℝ → ℝᴺ`, proliferation rate `F`, drug-induced death rate
`C(d, p)`, diffusion coefficient `D`, drug supply `Γ(I, d)`, initial data `p₀`, `d₀`, and the
weights `α`, `β`, `γ` of the cost `J`. The structure carries data only: the source's assumptions
are `Model.Assumptions` and `Model.OptimalityAssumptions`.
