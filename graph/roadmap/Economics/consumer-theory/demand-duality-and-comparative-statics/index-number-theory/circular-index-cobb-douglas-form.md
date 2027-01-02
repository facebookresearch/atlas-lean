# Circular price indexes are Cobb-Douglas

A price index that depends only on prices and satisfies circularity, commensurability, monotonicity and proportionality must be a fixed-weight geometric index. Its weights ignore quantities because the index is assumed to depend on prices only; circularity and the other axioms make them constant.

**Setting.** Let $P:\mathbb{R}^N_{++}\times\mathbb{R}^N_{++}\to\mathbb{R}_{++}$, written $P(p^0,p^1)$, satisfy for all positive arguments:

- circularity: $P(p^0,p^1)P(p^1,p^2)=P(p^0,p^2)$, and identity $P(p,p)=1$;
- commensurability: $P(\lambda\odot p^0,\lambda\odot p^1)=P(p^0,p^1)$ for $\lambda\in\mathbb{R}^N_{++}$;
- monotonicity: $P$ is nondecreasing in $p^1$ (componentwise);
- proportionality: $P(p,\mu p)=\mu$ for $\mu>0$.

**Theorem (Funke, Hacker and Voeller 1979).** There are $\alpha_1,\dots,\alpha_N\ge 0$ with $\sum_n\alpha_n=1$ such that

$$
P(p^0,p^1)=\prod_{n=1}^N\Big(\frac{p_n^1}{p_n^0}\Big)^{\alpha_n}.
$$

**Proof idea.** Circularity and identity give $P(p^0,p^1)=\varphi(p^1)/\varphi(p^0)$ with $\varphi(p)=P(\mathbf 1,p)$. Commensurability gives $\varphi(\lambda\odot p)=g(\lambda)\varphi(p)$ with $g$ multiplicative on $\mathbb{R}^N_{++}$; monotonicity makes each coordinate factor a power function with nonnegative exponent, and proportionality forces the exponents to sum to one.

## Depends on

- [Bilateral index number formulas](bilateral-index-formulas.md)

## Proof depends on

- [Inconsistency of Fisher's index tests](fisher-tests-inconsistency.md)

## Sources

- Funke, Hacker and Voeller (1979), Fisher's circular test reconsidered, Swiss Journal of Economics and Statistics 115, 677–687.
- [Frisch (1930), Necessary and Sufficient Conditions regarding the form of an Index Number Which Shall Meet Certain of Fisher's Tests, Journal of the American Statistical Association 25, 397–406 (earlier analysis of index forms meeting the circular test)](https://doi.org/10.1080/01621459.1930.10502212)
- [Related record: Characterization of Fisher's ideal index by three reversal tests, a note, Statistische Hefte 20 (1979), 54–60 (a companion characterization, not the circular-test paper)](https://doi.org/10.1007/bf02932771)
