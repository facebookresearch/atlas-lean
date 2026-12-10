# Markov chain and transition matrix of a PBN

This page treats the state process of a probabilistic Boolean network with gene perturbation as a process on the binary states of its genes. It asks what law moves the state from one step to the next, and how that law is built from the component networks and the perturbation rate.

**Setting.** A Boolean network (BN) on genes $x_1, \dots, x_n$ is a map $f : \{0,1\}^n \to \{0,1\}^n$ updated synchronously, $x(t+1) = f(x(t))$. A probabilistic Boolean network (PBN) consists of $r$ BNs $f^{(1)}, \dots, f^{(r)}$ with selection probabilities $c_1, \dots, c_r$ ($c_k > 0$, $\sum_k c_k = 1$) and a gene-perturbation rate $p \in [0, 1)$. At each step, with probability $(1-p)^n$ no gene is perturbed and the state is updated by a network $f^{(k)}$ chosen with probability $c_k$. Otherwise a nonzero random vector $\gamma \in \{0,1\}^n$ with independent $\Pr\{\gamma_i = 1\} = p$ flips the corresponding genes, $x \mapsto x \oplus \gamma$, where $\oplus$ is bit-wise addition modulo $2$. (When networks are chosen independently at every step, the network-switching probability does not enter the transition law.)

**Notation.** Matrices are indexed by pairs of states $s, w \in \{0,1\}^n$. For $k = 1, \dots, r$, $T_k$ is the $0/1$ transition matrix of $f^{(k)}$: $T_k(s, w) = 1$ iff $w = f^{(k)}(s)$, and $T_k(s, w) = 0$ otherwise. $\eta(s,w)$ is the Hamming distance between $s$ and $w$, the number of genes on which they differ. $\mathbf{1}[s \ne w]$ is $1$ when $s \ne w$ and $0$ when $s = w$. The rows of a matrix sum to $1$ when, for every state $s$, the sum of its entries over all $w$ in row $s$ is $1$.

**Theorem.** The state process is a homogeneous Markov chain on $\{0,1\}^n$ with transition matrix $T = \bar T + \tilde T$, where the sparse part is $\bar T = (1-p)^n \sum_{k=1}^r c_k T_k$ and $\tilde T$ is the $2^n \times 2^n$ matrix whose entry in row $s$ and column $w$ is $\tilde T_{s,w} = p^{\eta(s,w)} (1-p)^{n - \eta(s,w)} \, \mathbf{1}[s \ne w]$. Rows of $T$ sum to $1$. The sparse part $\bar T$ has at most $r 2^n$ nonzero entries and can be assembled in $O(n\, r\, 2^n)$ operations, and $\tilde T_{s,w}$ depends only on $\eta(s,w)$, so it takes at most $n$ distinct off-diagonal values.

## Depends on

None.

## Proof depends on

None.

## Expansion

A transition $s \to w$ happens either by the network update (probability $(1-p)^n c_k$ for $w = f^{(k)}(s)$) or by perturbation, where the specific flip pattern $\gamma = s \oplus w \ne 0$ has probability $p^{\eta}(1-p)^{n-\eta}$. Summing over $\eta \ge 1$ with $\binom{n}{\eta}$ patterns gives $1 - (1-p)^n$, so rows sum to one.

## Sources

- Y. Xiao, "A tutorial on analysis and simulation of Boolean gene regulatory network models", Current Genomics 10 (2009), 511–525, Section 3.1.1 (Eqs. (5)–(8)) and Section 3.1.2 (a Boolean model is a homogeneous Markov chain with Markov matrix $T$), <https://doi.org/10.2174/138920209789208237> (PMC2808677).
- I. Shmulevich, E. R. Dougherty, S. Kim, W. Zhang, "Probabilistic Boolean networks: a rule-based uncertainty model for gene regulatory networks", Bioinformatics 18 (2002), 261–274, <https://doi.org/10.1093/bioinformatics/18.2.261>.
