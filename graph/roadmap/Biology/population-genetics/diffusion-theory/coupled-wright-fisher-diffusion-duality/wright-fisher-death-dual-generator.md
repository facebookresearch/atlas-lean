# Wright–Fisher generator identity for death-process duality

Fix an integer $K\ge 2$ and parameters $\alpha_i>0$ for $1\le i\le K$. Set $\theta=\sum_{i=1}^K\alpha_i$ and $\Delta_K=\{x\in[0,1]^K:\sum_{i=1}^K x_i=1\}$. On restrictions of ambient polynomials to $\Delta_K$, let $L$ be the [neutral Wright–Fisher generator with parent-independent mutation](../wright-fisher-diffusion-with-selection-and-mutat/k-allele-generator-with-parent-independent-mutation.md), with drift $(\alpha_i-\theta x_i)/2$ in coordinate $i$. For $n=(n_1,\ldots,n_K)\in\mathbb{Z}_{\ge 0}^K$, put $|n|=\sum_{i=1}^K n_i$ and define

$$
h_n(x)=\frac{\Gamma(\theta+|n|)}{\Gamma(\theta)}\prod_{i=1}^K\left(\frac{\Gamma(\alpha_i)}{\Gamma(\alpha_i+n_i)}x_i^{n_i}\right).
$$

Here $\Gamma$ is the gamma function and $x_i^0=1$ also at $x_i=0$. If $e_i$ denotes the $i$th coordinate unit vector, then for every $x\in\Delta_K$,

$$
(Lh_n)(x)=\frac{\theta+|n|-1}{2}\sum_{\substack{1\le i\le K\\ n_i>0}}n_i\bigl(h_{n-e_i}(x)-h_n(x)\bigr).
$$

The empty sum is zero. The right-hand side is the generator of the continuous-time chain that jumps from $n$ to $n-e_i$ at rate $n_i(\theta+|n|-1)/2$ for $n_i>0$, applied to the function $n\mapsto h_n(x)$.

## Depends on

- [The K-allele generator with parent-independent mutation](../wright-fisher-diffusion-with-selection-and-mutat/k-allele-generator-with-parent-independent-mutation.md)

## Proof depends on

None.

## Sources

- O. Papaspiliopoulos, M. Ruggiero and D. Spanò, "Conjugacy properties of time-evolving Dirichlet and gamma random measures", Electron. J. Stat. 10 (2016), 3452–3489, doi:10.1214/16-EJS1194, Section 4.2, proof of Proposition 4.1, p. 3478, equations (4.4) and (4.6) and the generator calculation following (4.6).
