# Friedkin–Johnsen stubborn-agent opinion model

Let a finite nonempty set of agents be given, together with a row-stochastic social influence matrix $W$ indexed by the agents (nonnegative entries, each row summing to $1$), susceptibilities $\lambda_i \in [0, 1]$ with [susceptibility matrix](susceptibility-matrix.md) $\Lambda = \operatorname{diag}(\lambda_i)$, an anchor (innate-opinion) vector $u$ and an initial opinion vector $x_0$. The **Friedkin–Johnsen opinion trajectory** is the sequence $(x(t))_{t \in \mathbb{N}}$ of real opinion vectors with $x(0) = x_0$ and

$$
x(t + 1) = \Lambda\, W x(t) + (I - \Lambda) u \qquad (t \in \mathbb{N}),
$$

where $W x(t)$ is one step of [DeGroot opinion dynamics](de-groot/degroot-opinion.md) from $x(t)$. An agent with $\lambda_i = 0$ keeps its anchor: $x_i(t + 1) = u_i$. The sources often take the anchor to be the initial opinions, which is the special case $x_0 = u$.

## Remarks

The source's claims beyond the statement above. Parsegov, Proskurnikov, Tempo and Friedkin present model (1) as a natural generalization of DeGroot's iterated pooling of opinions, which is its case $\Lambda = I_n$; and their Definition 2 (stubbornness and oblivion) calls agent $i$ stubborn when $\lambda_{ii} < 1$, and totally stubborn when $\lambda_{ii} = 0$ (Section III of the version read).

## Sources

- N. E. Friedkin and E. C. Johnsen, ["Social influence and opinions"](https://doi.org/10.1080/0022250X.1990.9990069), *Journal of Mathematical Sociology* 15 (1990), no. 3–4, 193–206, Equations (1)–(3).
- S. E. Parsegov, A. V. Proskurnikov, R. Tempo, and N. E. Friedkin, ["Novel multidimensional models of opinion dynamics in social networks"](https://doi.org/10.1109/TAC.2016.2613905), *IEEE Transactions on Automatic Control* 62 (2017), no. 5, 2270–2285, Section II; read in the version arXiv:1505.04920v5, whose Section III, "The FJ and DeGroot models", gives equation (1) and Definition 2.
