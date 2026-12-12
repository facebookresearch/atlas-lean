# Inverted Dirichlet law of adaptive allele-frequency ratios

**Model.** The interpretation is a panmictic haploid population with forward mutation only, complete redundancy of derived alleles and fitness $s_b Z$, where the trait $Z \in \{0, 1\}$ is $1$ exactly when a derived allele is present. The population adapts at $L \ge 1$ loci labelled $1, \dots, L$, and locus $1$ is the reference. Let $N_e > 0$, let $\mu_i > 0$ be the mutation rate at locus $i$, set $\Theta_i = 2N_e\mu_i$, and let $s_b > 0$.

**Establishment chain.** For lineage counts $k = (k_1, \dots, k_L)$, a locus $i$ and $s > 0$, let

$$q_s(k, i) = \frac{k_i s + \Theta_i s}{\sum_{j=1}^{L}(k_j s + \Theta_j s)}.$$

For a sequence of loci $a = (a_0, a_1, \dots)$, let $k^a_i(n)$ be the number of the first $n$ terms of $a$ equal to $i$, starting with no immortal lineages. On a probability space, a measurable random sequence of loci $A = (A_0, A_1, \dots)$, where $A_n$ is the locus that receives the next new lineage after $n$ events, is the Yule establishment chain with splitting rate $s$ and immigration rates $\Theta_i s$ if, for every $n$ and every sequence of loci $a$, the probability that $A_m = a_m$ for all $m < n$ is $\prod_{m < n} q_s(k^a(m), a_m)$. Let $A$ be this chain for $s = s_b$, and write $k_i(n) = k^A_i(n)$.

**Theorem.** Under these assumptions:

1. For all lineage counts $k$ and every locus $i$, $q_{s_b}(k, i) = (k_i + \Theta_i)\big/\sum_{j=1}^{L}(k_j + \Theta_j)$, and for every $s > 0$ the same sequence $A$ is also the Yule establishment chain with splitting rate $s$ and immigration rates $\Theta_i s$.
2. Let $G_1, \dots, G_L$ be independent, with $G_i$ gamma distributed with shape $\Theta_i$ and rate $1$. The law of $(G_i/G_1)_{i=2}^{L}$ is a probability law on $\mathbb{R}^{L-1}$ whose density with respect to Lebesgue measure is

    $$\frac{1}{B[\Theta]}\prod_{j=2}^{L} x_j^{\Theta_j - 1}\Big(1 + \sum_{i=2}^{L} x_i\Big)^{-\sum_{i=1}^{L}\Theta_i}$$

    at $x = (x_2, \dots, x_L) \in (0,\infty)^{L-1}$ and $0$ elsewhere, where $B[\Theta] = \prod_{j=1}^{L}\Gamma(\Theta_j)\big/\Gamma\big(\sum_{j=1}^{L}\Theta_j\big)$. This is the inverted Dirichlet law.
3. There is a random vector $R = (R_2, \dots, R_L)$ with the inverted Dirichlet law such that, almost surely, every $R_i$ is positive, the reference count $k_1(n)$ tends to infinity as $n \to \infty$, the reference count at its $m$-th hitting time $\tau_m$ equals $m$ for every $m$, and the ratios $(k_i(n)/k_1(n))_{i=2}^{L}$ converge to $R$ as $n \to \infty$. Here $\tau_m$ is the first $n$ with $k_1(n) \ge m$ ($0$ if there is none), and a ratio with $k_1(n) = 0$ is taken to be $0$. The ratios also converge in distribution to $R$, both as $n \to \infty$ and at the hitting times $\tau_m$ as $m \to \infty$.
4. **Deterministic phase.** Let $a \le b$, and let $p_1(t), \dots, p_L(t)$ and $\bar Z(t)$, for $t \in \mathbb{R}$, be real-valued functions on the probability space, with $(p_1(t), \dots, p_L(t))$ measurable for every $t \in [a, b]$. Suppose that, almost surely, $p_i(a)/p_1(a) = R_i$ for $i = 2, \dots, L$, and, for every $t \in [a, b]$, $p_1(t) \ne 0$ and every $p_i$ has derivative $s_b\,p_i(t)(1 - \bar Z(t))$ at $t$. Then, almost surely, for every $t \in [a, b]$ and every $i = 2, \dots, L$, the ratio $p_i/p_1$ has derivative $0$ at $t$ and $p_i(t)/p_1(t) = R_i$. Moreover, for every $t \in [a, b]$, the vector $(p_i(t)/p_1(t))_{i=2}^{L}$ has the inverted Dirichlet law.

## Sources

- I. Höllinger, P. S. Pennings and J. Hermisson, "Polygenic adaptation: From sweeps to subtle frequency shifts", *PLoS Genetics* 15 (2019), e1008035, Methods, Equations (1) and (3)–(7), <https://doi.org/10.1371/journal.pgen.1008035> (PMC6443195).
