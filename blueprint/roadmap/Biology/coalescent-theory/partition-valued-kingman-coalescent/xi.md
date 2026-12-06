# Xi

`xi u k` is $\xi_k$. Start with $\xi_0$ equal to `u (.inl 0)`. For $k\ge 0$ set

$$
\xi_{k+1}=(\xi_k+X_{k+1})\eta_{k+1},
$$

where $X_{k+1}$ is `u (.inl (k + 1))` and $\eta_{k+1}$ is `u (.inr k)`. Under
`limitMeasure` these inputs and the initial value are jointly independent: $\xi_0$ and
the innovations $X_{k+1}$ have rate-one exponential law, and the multipliers $\eta_{k+1}$
are uniform on $(0,1)$. The multiplier in this update is also the second component of
the output pair $(\xi_{k+1},\eta_{k+1})$.

## Sources

- Linglong Yuan, *On a Markov chain related to the individual lengths in the recursive construction of Kingman's coalescent*, [arXiv:2310.14882v3](https://arxiv.org/abs/2310.14882v3), §3, (3.6) with the initial law of Theorem 2.
