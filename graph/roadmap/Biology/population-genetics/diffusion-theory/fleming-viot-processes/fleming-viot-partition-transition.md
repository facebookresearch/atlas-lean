# Fleming–Viot transition kernel on a finite partition

Let $E$ be a compact metric space with its Borel sigma-algebra, let $\theta>0$, and let $\nu_0$ be an atomless Borel probability measure on $E$. Let $P_t(x,\cdot)$ be the time-$t$ law of the Fleming–Viot diffusion with parent-independent mutation toward $\nu_0$, with mutation parameter $\theta$, started at a deterministic Borel probability measure $x$. Fix an integer $K\ge 2$ and pairwise disjoint Borel sets $A_1,\ldots,A_K$ with union $E$ and $\nu_0(A_i)>0$ for all $1\le i\le K$. For a probability measure $\mu$ on $E$, put $q(\mu)=(\mu(A_1),\ldots,\mu(A_K))$ and $a_i=\theta\nu_0(A_i)$. For $t>0$ and each nonnegative integer $m$, let $d_m(t)$ be the probability that a pure-death chain is in state $m$ at time $t$. The chain enters from infinity, meaning its state tends to infinity as $t\downarrow0$; it jumps from each integer $j\ge1$ to $j-1$ at rate $j(\theta+j-1)/2$, and zero is absorbing. If $\mu$ has law $P_t(x,\cdot)$, then the law of $q(\mu)$ is

$$
\sum_{m=0}^{\infty}d_m(t)
\sum_{\substack{(n_1,\ldots,n_K)\in\mathbb Z_{\ge0}^K\\n_1+\cdots+n_K=m}}
\frac{m!}{n_1!\cdots n_K!}\prod_{i=1}^K x(A_i)^{n_i}\,
\mathrm{Dir}(a_1+n_1,\ldots,a_K+n_K).
$$

Here $0^0=1$, and for positive $b_1,\ldots,b_K$, $\mathrm{Dir}(b_1,\ldots,b_K)$ is the law of $(G_i/\sum_{j=1}^K G_j)_{i=1}^K$ for independent positive variables $G_i$ with densities $s^{b_i-1}e^{-s}/\Gamma(b_i)$ on $s>0$.

## Depends on

- [Fleming–Viot diffusion with parent-independent mutation](fleming-viot-diffusion-with-parent-independent-m.md)

## Proof depends on

- [Ethier–Griffiths transition function of the Fleming–Viot process](ethier-griffiths-transition-function.md)
- [Dirichlet process](../../../../Probability/bayesian-statistics/dirichlet-process/dirichlet-process.md)

## Sources

- O. Papaspiliopoulos, M. Ruggiero and D. Spanò, "Conjugacy properties of time-evolving Dirichlet and gamma random measures", Electronic Journal of Statistics 10 (2016), 3452–3489, doi:10.1214/16-EJS1194, arXiv:1607.02896v2, Section 1.4, equation (7); Section 2.1.2, equations (10)–(11), pp. 14–15; Section 4.2, equation (43), p. 30.
