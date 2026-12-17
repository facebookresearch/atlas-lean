# Entropy threshold for independently sampled codewords

Fix a finite nonempty alphabet
of size $q\ge2$, a relative radius $0\le\rho\le1-1/q$, and a gap $\gamma>0$. For all sufficiently
large $n$ and every $M\ge2$, draw an independent uniform word for each label. With $R=\log_q(M)/n$
and $H=H_q(\rho)$ in base $q$, if $2R\le1-H-\gamma$, the probability of a pair within distance
$\lfloor\rho n\rfloor$ is at most $q^{-\gamma n}$. If $2R\ge1-H+\gamma$, the probability that
there is no such pair is at most $4q^{-\gamma n/2}$. Here $H_q$ is entropy normalized to base $q$.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §4.5, Exercise 4.5(1)–(2), p. 88. It asks for inverse-entropy bounds with slack. The floored radius and bounds q^(−γn) and 4q^(−γn/2) on the two failure probabilities are obtained here.
