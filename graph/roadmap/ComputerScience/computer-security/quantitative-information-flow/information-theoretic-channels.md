# Information-theoretic channels

A *channel* is a triple $(\mathcal X, \mathcal Y, C)$ where $\mathcal X$ is a finite **nonempty** set of secret inputs, $\mathcal Y$ a finite set of observable outputs, and $C$ is a channel matrix: an
$|\mathcal X| \times |\mathcal Y|$ matrix with entries in $[0, 1]$ whose rows each sum to $1$, $C[x, y]$ being the probability of output $y$ on input $x$; row normalization forces $\mathcal Y \ne \emptyset$ (see [The output alphabet is nonempty](../min-entropy-leakage/information-theoretic-channels/nonempty-output.md)).

## Remarks

The source's claims beyond the statement above. On deterministic channels: "Channel $C$ is deterministic if each entry of $C$ is either 0 or 1, implying that each row contains exactly one 1, which means that each input produces a unique output." On priors and joint distributions: "Given a prior distribution $\pi$ on $\mathcal X$, we can define a joint distribution $p$ on $\mathcal X \times \mathcal Y$ by $p(x, y) = \pi[x]C[x, y]$. [...] As shown in [19], $p$ is the unique joint distribution that recovers $\pi$ and $C$, in that $p(x) = \pi[x]$ and $p(y|x) = C[x, y]$ (if $p(x)$ is nonzero)." (Both Section II.) On cascades: "($C_2C_3$ denotes the cascade of $C_2$ and $C_3$, corresponding to multiplication of the channel matrices.)" (Section VI, after Theorem 6.1.)

## Sources

- M. S. Alvim, K. Chatzikokolakis, C. Palamidessi and G. Smith, "Measuring information leakage using generalized gain functions", *Proceedings of the 25th IEEE Computer Security Foundations Symposium (CSF 2012)*, copy at <https://www.chatzi.org/papers/csf12_gleakage.pdf>: Section II (channels, priors and the joint distribution) and Theorem 6.1 (cascades as products of channel matrices).
