# Posterior of a label sequence

For a hidden Markov model $g$, observations
$x_0, \dots, x_T$ and a labelling $\ell$, the posterior of a label sequence
$y = (y_0, \dots, y_T)$ is the total joint weight of the state paths $w$ with $\ell(w_i) = y_i$
for every $i \le T$, divided by the likelihood: $\Pr(y \mid x) = \sum_{w : \ell(w) = y}
\Pr(w \mid x)$.

## Sources

- Reynolds, Käll, Riffle, Bilmes and Noble (2008), Methods, "Decoding" (the most likely sequence of labels sums over all assignments that correspond to it).
