# Nonadaptive test lower bound for unequal priors

This page concerns nonadaptive group testing in which individuals are infected independently with unequal prior probabilities. It asks how many tests any such design needs so that the infection vector can be decoded with an error probability that tends to zero as the population grows.

**Setting.** $N$ individuals are independently infected with prior probabilities $p_i\le\tfrac12$, collected in the prior vector $\mathbf p=(p_1,\dots,p_N)$. The priors may depend on $N$. A nonadaptive testing matrix with $T$ rows pools individuals. A pool tests positive iff it contains an infected member, and the infection vector is decoded from the outcomes. The error is the probability that the decoded vector differs from the infection vector. Write $p_{\min}=\min_ip_i$, $p_{\max}=\max_ip_i$ and $\bar p=\frac1N\sum_{i=1}^Np_i$ for the mean prior. A prior vector is **$\eta$-bounded** if $\max_ip_i/\min_ip_i\le\eta$. $T=\Omega(f(N))$ means that $T\ge c\,f(N)$ for a constant $c>0$ and all large $N$.

**Theorem.** Suppose that $Np_{\min}\to\infty$ as $N\to\infty$. Then driving the error to $0$ as $N\to\infty$ requires
$$T=\Omega\big(\min\{N,\ N\,p_{\min}\log N\}\big).$$
If $\mathbf{p}$ is $\eta$-bounded for a constant $\eta$, then $T=\Omega(\min\{N,\,N\bar p\log N\})=\Omega(\min\{N,\,Np_{\max}\log N\})$, with $\bar p$ the mean prior.

The hypothesis $Np_{\min}\to\infty$ is needed. Take $p_i=(1+i/N)/(N\sqrt{\log N})$. These priors are eventually at most $\tfrac12$ and are $2$-bounded. A decoder that always returns the all-uninfected vector errs with probability at most $\sum_ip_i\le2/\sqrt{\log N}$, which tends to $0$, and one test suffices. But $\min\{N,Np_{\min}\log N\}\ge\sqrt{\log N}$, which tends to infinity.

## Expansion

With priors at most $\tfrac12$, lowering a prior cannot increase the optimal error, as shown on [Optimal testing error is monotone in the priors](optimal-testing-error-is-monotone-in-the-priors.md). This reduces the heterogeneous problem to the homogeneous one at $p_{\min}$. For that problem, heuristically, the classical counting bound says $T$ tests can resolve at most $2^T$ outcomes, while the entropy of the infection vector is about $Nh(p)\approx Np\log(1/p)$, with $h$ the binary entropy. This gives the $Np\log N$ order.

## Sources

- Sundara Rajan Srinivasavaradhan, Pavlos Nikolopoulos, Christina Fragouli and Suhas Diggavi, "Dynamic group testing to control and monitor disease progression in a population", arXiv:2106.10765 (2021), Theorem 1 and Corollary 2, including the definition of $\eta$-bounded priors, <https://doi.org/10.48550/arXiv.2106.10765>.
