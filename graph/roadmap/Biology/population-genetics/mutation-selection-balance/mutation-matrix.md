# Mutation matrix of phase-variable genes

For real numbers $p_i, q_i$, $i = 1, \dots,
\ell$, let

$$T_i = \begin{pmatrix} 1 - p_i & p_i\\ q_i & 1 - q_i\end{pmatrix},$$

with rows and columns indexed by the two states of gene $i$. The mutation matrix is the tensor
product $T = T_1 \otimes \cdots \otimes T_\ell$ on the $2^\ell$ genotypes
$x = (x_1, \dots, x_\ell)$, each $x_i$ one of the two states:

$$T(x, y) = \prod_{i=1}^{\ell} T_i(x_i, y_i).$$

When $0 < p_i, q_i < 1$, $T(x, y)$ is the probability that a bacterium of genotype $x$ has
genotype $y$ one generation later, each gene $i$ switching from its first state to its second
with probability $p_i$ and back with probability $q_i$, independently of the others.

## Sources

- C. D. Bayliss, C. Fallaize, R. Howitt and M. V. Tretyakov, "Mutation and Selection in Bacteria: Modelling and Calibration", Bulletin of Mathematical Biology 81 (2019), 639–675, numbering as in arXiv:1803.01767v2, eqs. (2.11)–(2.12), p. 8, where $T$ is the matrix of transition probabilities of the mutation model under the independence assumption, with $0 < p_i, q_i < 1$ (Assumption 2.2).
