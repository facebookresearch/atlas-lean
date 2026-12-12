# Posterior label marginals

For a hidden Markov model $g$ with weights in a semifield,
observations $x_0, \dots, x_T$ and a labelling $\ell$ of the states, the posterior marginal of
the label $a$ at a position $i \le T$ is
$\pi_i(a) = \sum_{s : \ell(s) = a} \gamma_{i, T - i}(s)$, the sum of the forward-backward smoothed
weights of the states labelled $a$. For nonnegative weights and a nonzero likelihood these
marginals are probabilities (`labelPosterior_nonneg`, `sum_labelPosterior`); for general
semifield weights they are only these sums of ratios.

## Sources

- Reynolds, Käll, Riffle, Bilmes and Noble (2008), Methods, "Decoding" (posterior label probabilities from the first stage, all other hidden variables marginalized out).
