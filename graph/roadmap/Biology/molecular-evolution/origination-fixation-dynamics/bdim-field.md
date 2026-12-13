# Right-hand side of the master birth, death and innovation model

For a natural number
$N$, birth rates $\lambda : \mathbb{N} \to \mathbb{R}$ (`lam`), death rates
$\delta : \mathbb{N} \to \mathbb{R}$ (`del`), an innovation rate $\nu$, class sizes
$f : \mathbb{N} \to \mathbb{R}$ and a class $i$, the number
$-(\lambda_1 + \delta_1) f_1 + \delta_2 f_2 + \nu$ if $i = 1$,
$\lambda_{i-1} f_{i-1} - (\lambda_i + \delta_i) f_i + \delta_{i+1} f_{i+1}$ if $i \ne 1$ and
$i < N$, and $\lambda_{N-1} f_{N-1} - \delta_N f_N$ otherwise.

## Sources

- introduced here, for the master BDIM of G. P. Karev, Y. I. Wolf, A. Y. Rzhetsky, F. S. Berezovskaya and E. V. Koonin, "Birth and death of protein domains: a simple model of evolution explains power law behavior", BMC Evol. Biol. 2 (2002) 18, Eq. (2.2), which is stated there for the classes $1 \le i \le N$ of families with $i$ domains, with birth rates $\lambda_i$, death rates $\delta_i$ and innovation rate $\nu$.
