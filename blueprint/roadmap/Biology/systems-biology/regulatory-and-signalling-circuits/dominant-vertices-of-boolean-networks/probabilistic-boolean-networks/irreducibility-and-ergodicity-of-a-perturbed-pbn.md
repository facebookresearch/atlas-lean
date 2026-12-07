# Irreducibility and ergodicity of a perturbed PBN

This page looks at a probabilistic Boolean network whose genes are flipped at random with a rate strictly between 0 and 1. It asks whether its Markov chain is irreducible and aperiodic, and so whether it has one long-run distribution that it reaches from every initial condition.

**Setting.** A Boolean network (BN) on genes $x_1, \dots, x_n$ is a map $f : \{0,1\}^n \to \{0,1\}^n$ updated synchronously, $x(t+1) = f(x(t))$. A probabilistic Boolean network (PBN) consists of $r$ BNs $f^{(1)}, \dots, f^{(r)}$ with selection probabilities $c_1, \dots, c_r$ ($c_k > 0$, $\sum_k c_k = 1$) and a gene-perturbation rate $p \in [0, 1)$. At each step, with probability $(1-p)^n$ no gene is perturbed and the state is updated by a network $f^{(k)}$ chosen with probability $c_k$. Otherwise a nonzero random vector $\gamma \in \{0,1\}^n$ with independent $\Pr\{\gamma_i = 1\} = p$ flips the corresponding genes, $x \mapsto x \oplus \gamma$. The state process is a Markov chain on $\{0,1\}^n$ with transition matrix $T = \bar T + \tilde T$, where $\bar T = (1-p)^n \sum_{k=1}^r c_k T_k$, $T_k(s, w) = 1$ iff $w = f^{(k)}(s)$ (and $0$ otherwise), and $\tilde T$ has entries $\tilde T_{s,w} = p^{\eta(s,w)} (1-p)^{n - \eta(s,w)} \, \mathbf{1}[s \ne w]$, with $\eta(s,w)$ the Hamming distance between $s$ and $w$. The entry $T(s, w)$ is the probability that the state moves from $s$ to $w$ in one step.

**Definitions.** The chain is irreducible if it can go from every state to every state, not necessarily in one step. A state has period $d$ if returns to it are possible only in numbers of steps that are multiples of $d$, and the chain is aperiodic if no state has period greater than $1$. The chain is ergodic if it is irreducible and aperiodic. A stationary distribution is a probability vector $\pi$ on $\{0,1\}^n$ with $\pi T = \pi$ and $\sum_s \pi(s) = 1$, where $\pi(s)$ is its value at state $s$.

**Theorem.** Let $0 < p < 1$. All off-diagonal entries of $T$ are positive, so the chain is irreducible and has a unique stationary distribution $\pi$ ($\pi T = \pi$, $\sum_s \pi(s) = 1$). For $n \ge 2$ it is also aperiodic, hence ergodic: the distribution at time $t$ converges to $\pi$ from every initial condition. (For $n = 1$ the negation network gives a chain of period $2$, which still has a unique stationary law.)

## Depends on

- [Markov chain and transition matrix of a PBN](markov-chain-and-transition-matrix-of-a-pbn.md)

## Proof depends on

- [Markov chain and transition matrix of a PBN](markov-chain-and-transition-matrix-of-a-pbn.md)
- [Convergence theorem for finite Markov chains](../../../../../Probability/markov-chains/convergence-theorem-for-finite-markov-chains/exists-tv-dist-pow-le.md)
- [Uniqueness of the stationary distribution](../../../../../Probability/markov-chains/convergence-theorem-for-finite-markov-chains/stationary-unique.md)
- [Existence of a stationary distribution for finite Markov chains](../../../../../Probability/markov-chains/convergence-theorem-for-finite-markov-chains/exists-stationary.md)

## Expansion

With $p > 0$ every state reaches every other in one step; with at least $4$ states there are closed walks of lengths $2$ and $3$ through any state, so the period is $1$. The source uses $\pi$ to define long-run attractor probabilities, which are the natural model counterparts of phenotype frequencies.

## Sources

- Y. Xiao, "A tutorial on analysis and simulation of Boolean gene regulatory network models", Current Genomics 10 (2009), 511–525, Section 3.1.3 (ergodicity of a PBN, proof credited to Shmulevich, Dougherty and Zhang), <https://doi.org/10.2174/138920209789208237> (PMC2808677).
