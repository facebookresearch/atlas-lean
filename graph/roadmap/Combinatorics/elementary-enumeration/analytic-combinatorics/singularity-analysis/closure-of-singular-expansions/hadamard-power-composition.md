# Hadamard product of two algebraic powers

Take $a,b\in\mathbb R$ with $a,b,a+b\notin\mathbb Z$. Use the principal logarithm for powers of $1-z$. Let $[w^n]$ denote the $n$th Taylor coefficient at zero in the variable $w$. On $|z|<1$ define the Hadamard product by

$$
h(z)=\sum_{n\ge0}\bigl([w^n]\,(1-w)^a\bigr)\bigl([w^n]\,(1-w)^b\bigr)\,z^n.
$$

For $x\in\mathbb C$ and $k\ge0$ integral, write $x^{\overline k}$ for the product of $x+i$ over integers $0\le i<k$, with empty product $1$. Using the gamma function $\Gamma$, put

$$
\begin{aligned}
\lambda_k&=\frac{\Gamma(1+a+b)}{\Gamma(1+a)\Gamma(1+b)}\frac{(-a)^{\overline k}(-b)^{\overline k}}{(-a-b)^{\overline k}},\\
\mu_k&=\frac{\Gamma(-a-b-1)}{\Gamma(-a)\Gamma(-b)}\frac{(1+a)^{\overline k}(1+b)^{\overline k}}{(2+a+b)^{\overline k}}.
\end{aligned}
$$

The nonintegrality conditions exclude poles in the gamma factors and zeros in the denominators. The function $h$ continues holomorphically to a Delta domain $D$ at $1$. Its expansion there is

$$
h(z)\sim\sum_{k\ge0}\lambda_k\frac{(1-z)^k}{k!}+\sum_{k\ge0}\mu_k\frac{(1-z)^{a+b+1+k}}{k!}\qquad(z\longrightarrow1,\ z\in D).
$$

The two exponent sequences are to be read together: at any real cutoff $T$, retaining all exponents strictly less than $T$ leaves an error of order $O(|1-z|^T)$. No formula for integral $a$, $b$ or $a+b$ is asserted here.

## Depends on

- [Hadamard product of power series](../../../../../Analysis/complex-analysis/geometric-function-theory/univalent-functions/classical-problems-on-univalent-functions/hadamard-product.md)
- [Delta domains](../transfer-theorems/transfer-in-delta-domains/delta-domain.md)
- [Algebraic and logarithmic model functions](../transfer-theorems/algebraic-logarithmic-models.md)
- [The complex gamma function has no zeros away from its poles](../../../../../Analysis/special-functions/gamma-function/gamma-function-no-zeros.md)

## Proof depends on

- [Generalized hypergeometric function](../../../../../Analysis/special-functions/hypergeometric-functions/generalized-hypergeometric-series/generalized-hypergeometric-value.md)
- [Generalized hypergeometric coefficient](../../../../../Analysis/special-functions/hypergeometric-functions/generalized-hypergeometric-series/generalized-hypergeometric-coefficient.md)
- [Continuation of the Gauss hypergeometric function to the slit plane](../../../../../Analysis/special-functions/hypergeometric-functions/gauss-hypergeometric-continuation-to-the-slit-plane.md)
- [Connection formula of the Gauss hypergeometric function at 1](../../../../../Analysis/special-functions/hypergeometric-functions/gauss-hypergeometric-connection-formula-at-one.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, [*Analytic Combinatorics*](https://ac.cs.princeton.edu/home/AC.pdf), first edition, Cambridge University Press, 2009: Definition VI.1, p. 389; §VI.10.2, (56) and Theorem VI.10, p. 422; rising-product convention and proof, (57)–(60), p. 423; Appendix B.3, (15), p. 746. Theorem VI.10 gives the expansion in a Delta domain. Its proof takes the connection formula from classical hypergeometric theory; it does not separately prove continuation to the slit plane.
