# Decoding attains position-wise maxima carried by an admissible path

Let the label
weights $\pi$ be nonnegative and let $z = (z_0, \dots, z_T)$ be an admissible state path such
that, at every position $i \le T$, $\pi_i(\ell(z_i)) > 0$ is the largest weight
$\max_b \pi_i(b)$. Then the posterior-Viterbi path $\hat z$ satisfies
$\pi_i(\ell(\hat z_i)) = \pi_i(\ell(z_i))$ at every position $i \le T$.

## Sources

- Reynolds, Käll, Riffle, Bilmes and Noble (2008), Methods, "Decoding".
