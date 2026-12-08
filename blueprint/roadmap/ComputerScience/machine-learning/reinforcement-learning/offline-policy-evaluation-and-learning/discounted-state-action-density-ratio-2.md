# Discounted state-action density ratio

For finite nonempty state and action spaces, let
`d p = occupancy M γ hM hγ0 hγ1 (fun s a => πe.prob s a) ⟨πe.prob_nonneg, πe.sum_prob⟩ μ.weights p`
be the evaluation policy's normalized discounted occupancy from `μ`, and let
`b (s, a) = ν.weights s * πb.prob s a` be the data distribution over state-action pairs, with
arbitrary state distribution `ν`; it need not be the behavior policy's occupancy. The ratio is
`w p = d p / b p`, where Lean's convention `x / 0 = 0` gives the page's zero extension at pairs
with `b p = 0`; values at zero-mass pairs do not affect expectations under `b`. Coverage
`d p ≤ Cw * b p` is assumed explicitly by users of the ratio (see
`discountedStateActionDensityRatio_return`): a bound on the zero-extended ratio alone does not
imply it. `M.reward` is the conditional mean reward.

## Sources

- M. Uehara, J. Huang and N. Jiang, *Minimax Weight and Q-Function Learning for Off-Policy Evaluation*, ICML 2020, PMLR 119:9659–9668, arXiv:1910.12809v4, §§2–4, equations (1)–(4) and Assumptions 1–2 (finite spaces with counting measure).
