# Label marginals are posterior probabilities

For every position $i \le T$ and label
$a$, the label marginal $\pi_i(a)$ is the total joint weight of the state paths $w$ of length
$T + 1$ with $\ell(w_i) = a$ and the observations $x_0, \dots, x_T$, divided by the likelihood
of $x_0, \dots, x_T$.

## Sources

- Reynolds, Käll, Riffle, Bilmes and Noble (2008), Methods, "Decoding".
