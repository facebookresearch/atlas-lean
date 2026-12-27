# Single-vertex SIRS update

Given configuration $X$ on a locally finite simple graph,
vertex $i$ has $m$ infected neighbours. In state $0$ it moves to $1$ with probability
$1-(1-β)^m$, in state $1$ to $2$ with probability $δ$, and in state $2$ to $0$ with
probability $γ$. Otherwise it stays put. States $0,1,2$ mean susceptible, infected and
recovered. The formula extends to all real parameters, with the probability interpretation
for $β,δ,γ$ in $[0,1]$ and the convention $0^0=1$.

## Sources

- [N. Azizan Ruhi and B. Hassibi, *SIRS Epidemics on Complex Networks: Concurrence of Exact Markov Chain and Approximated Models* (arXiv:1503.07576, 2015, §II)](<https://arxiv.org/abs/1503.07576>) (not read; unverified).
