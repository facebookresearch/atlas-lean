# Multiplication of replicated sharings: resharing

Let $R$ be a commutative ring and let
$x$, $y$ and $\alpha$ be triples of shares. The triple whose entry $i$ is $z_i + \alpha_i$, where
$z$ is the triple of local products of $x$ and $y$: the value that party $i$ sends to party $i - 1$,
so that party $i$ holds the pair $(z_i + \alpha_i, z_{i+1} + \alpha_{i+1})$.

## Sources

- introduced here, for the resharing in the multiplication $\Pi_{\mathrm{Mult}}$ of Wagh et al. (*Falcon*, Proceedings on Privacy Enhancing Technologies 2021(1), §3.2, p. 193), which is stated there for shares modulo an integer $m$ and a 3-out-of-3 secret sharing $\alpha$ of $0$.
