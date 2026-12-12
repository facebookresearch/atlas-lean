# Two-way substitution: rate matrix of a sequence

For reals $\mu$ and $\nu$ and a natural
number $n$, `seqRate μ ν n` is the matrix indexed by the configurations $\sigma$
(`Fin n → Fin 2`), which give each of the $n$ units a state $0$ or $1$. Its entry at
$(\sigma, \tau)$ is the sum, over the units $i$ and the states $b$ such that $\tau$ is $\sigma$
with the state of unit $i$ replaced by $b$ (`Function.update σ i b`), of the entry of
`unitRate μ ν` at $(\sigma_i, b)$.

## Sources

- introduced here, for a sequence of units under two-way substitutions alone of R. J. McGinty, D. J. Balick, S. M. Mirkin and S. R. Sunyaev, Nature Communications 17 (2026), 93 (PMC12769509, the version read), which is described there for the whole genome, each unit substituted at the rates $\mu$ and $\nu$ (Methods, "Analytic modeling of repeat length dynamics", "Short repeat regime").
