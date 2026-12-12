# Arratia–Barbour–Tavaré Feller coupling theorem for Ewens sampling

This node covers the theorem of R. Arratia, A. D. Barbour, and S. Tavaré (1992, 2003) using the Feller coupling to give an explicit total-variation distance bound between the small-allele-count vector of the Ewens sampling formula and independent Poisson random variables. Let $(C_1^{(n)}, \dots, C_n^{(n)})$ be the allele-count configuration of a sample of size $n$ drawn from the Ewens sampling formula with scaled mutation parameter $\theta > 0$ (where $C_j^{(n)}$ is the number of alleles observed exactly $j$ times), and let $Z_1, Z_2, \dots$ be independent random variables with $Z_j \sim \mathrm{Poisson}(\theta / j)$. Constructing $(C_1^{(n)}, \dots, C_n^{(n)})$ and $(Z_1, Z_2, \dots)$ on a common probability space from a single sequence of independent Bernoulli indicators $\xi_i \sim \mathrm{Bernoulli}(\theta / (\theta + i - 1))$ (the Feller coupling), Arratia, Barbour, and Tavaré proved that for every $1 \le b \le n$,

$$
d_{\mathrm{TV}}\!\left(\mathcal{L}(C_1^{(n)}, \dots, C_b^{(n)}),\; \mathcal{L}(Z_1, \dots, Z_b)\right) \le c(\theta)\,\frac{b}{n}
$$

(with explicit constant $c(\theta)$ and exact asymptotics as $b/n \to 0$).

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Definition of the Feller coupling: independent Bernoulli($\theta / (\theta + i - 1)$) indicators $\xi_i$, spacings between $1$s generating the exact Ewens configuration $(C_1^{(n)}, \dots, C_n^{(n)})$, and infinite-horizon spacings generating $(Z_1, Z_2, \dots)$.
2. Proof that $Z_j$ are mutually independent $\mathrm{Poisson}(\theta / j)$ random variables (Arratia–Barbour–Tavaré).
3. Explicit coupling-event bound on $\mathbb{P}((C_1^{(n)}, \dots, C_b^{(n)}) \ne (Z_1, \dots, Z_b))$, proving the $O(b/n)$ total-variation bound.

## Sources

- R. Arratia, A. D. Barbour, and S. Tavaré, "Poisson process approximations for the Ewens sampling formula", *The Annals of Applied Probability* 2 (1992), 519–535.
- R. Arratia, A. D. Barbour, and S. Tavaré, *Logarithmic Combinatorial Structures: A Probabilistic Approach*, European Mathematical Society, Zürich, 2003.
