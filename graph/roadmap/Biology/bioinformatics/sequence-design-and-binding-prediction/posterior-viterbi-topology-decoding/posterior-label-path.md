# Position-wise posterior decoding of labels

For label weights $\pi_i(a)$ on the labels
$0, \dots, m - 1$, the position-wise decoded label sequence of length $T + 1$ takes at each
position $i \le T$ the first label $a$ of largest weight $\pi_i(a)$.

## Sources

- Reynolds, Käll, Riffle, Bilmes and Noble (2008), Methods, "Decoding" (defining a sequence of labels directly based on the posterior probabilities).
