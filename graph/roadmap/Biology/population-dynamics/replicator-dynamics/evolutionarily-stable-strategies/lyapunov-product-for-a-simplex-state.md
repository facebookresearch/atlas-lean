# Lyapunov product for a simplex state

**Definition (Hofbauer, Schuster and Sigmund, p. 610, paragraph after D3).** For a positive integer $n$, let $S_n$ be the simplex of vectors in $\mathbb R^n$ with nonnegative coordinates summing to $1$. For a reference state $p\in S_n$, define the unnormalized Lyapunov product at $x\in S_n$ by

$$
P_p(x)=\prod_{i:\,p_i>0}x_i^{p_i}.
$$

An index with $p_i=0$ contributes no factor. If $p_i>0$ and $x_i=0$, its factor is $0$.

## Sources

- J. Hofbauer, P. Schuster and K. Sigmund, A note on evolutionary stable strategies and game dynamics, J. Theor. Biol. 81 (1979), 609–612, p. 610, paragraph after D3. <https://doi.org/10.1016/0022-5193(79)90058-4>
