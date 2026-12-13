# Kauffman–Levin and Weinberger NK fitness landscape theorem

This node covers the probabilistic analysis of S. A. Kauffman and S. Levin (1987), E. D. Weinberger (1991) and S. N. Evans and D. Steinsaltz (2002) for the tunably rugged $NK$ epistatic fitness landscape on the binary hypercube $\{0, 1\}^N$. In the $NK$ model, each locus $i \in \{1, \dots, N\}$ interacts epistatically with $K$ other loci ($0 \le K \le N - 1$), contributing an i.i.d. random fitness component $f_i(x_i, x_{i_1}, \dots, x_{i_K})$, and total fitness is $F(x) = \frac{1}{N}\sum_{i=1}^N f_i$. The foundational mathematical theorems establish:

1. *Exact autocorrelation function* (Weinberger, 1991): For any interaction scheme in which each locus reads $K + 1$ loci, the correlation of $F$ between two genotypes at Hamming distance $d$, averaged over all such pairs, is $\rho(d) = \prod_{j=0}^{d-1} \bigl(1 - \frac{K+1}{N-j}\bigr) \approx (1 - (K+1)/N)^d$, so the correlation length is approximately $N / (K + 1)$.
2. *Local optima*: With a fitness distribution without atoms, for $K = 0$ (additive) there is almost surely a unique local maximum, which is the global maximum (Weinberger, 1991), and for $K = N - 1$ (house-of-cards / uncorrelated) the expected number of local maxima is exactly $2^N / (N + 1)$ (Kauffman–Levin, 1987). For fixed $K \ge 1$ and adjacent neighbourhoods (locus $i$ reads loci $i, i + 1, \dots, i + K$, indices modulo $N$), with a fitness distribution bounded below, Evans and Steinsaltz (2002, Theorem 7) prove that

    $$
    \lim_{N \to \infty} \bigl(\mathbb{E}[\text{number of local maxima}]\bigr)^{1/N} = 2\lambda_K^{1/(K+1)},
    $$

    where $\lambda_K$ is the spectral radius of an integral operator determined by $K$ and the fitness distribution; the expected number of local maxima therefore grows exponentially in $N$, at this rate.

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Formal definition of the $NK$ fitness landscape on $\{0, 1\}^N$ under adjacent- and random-neighbor interaction schemes.
2. Exact derivation of the autocorrelation function $\rho(d)$ and Fourier–Walsh spectral power distribution by interaction order $p \le K + 1$.
3. Exact proof of the $K = 0$ uniqueness theorem and the $K = N - 1$ expected optima count $2^N / (N + 1)$, and, for fixed $K \ge 1$ with adjacent neighbourhoods, the Evans–Steinsaltz exponential growth rate $2\lambda_K^{1/(K+1)}$ of the expected number of local optima.

## Sources

- E. D. Weinberger, "Local properties of Kauffman's $N$-$k$ model: a tunably rugged energy landscape", *Physical Review A* 44 (1991), 6399–6413.
- S. A. Kauffman and S. Levin, "Towards a general theory of adaptive walks on rugged landscapes", *Journal of Theoretical Biology* 128 (1987), 11–45.
- S. N. Evans and D. Steinsaltz, "Estimating some features of $NK$ fitness landscapes", *The Annals of Applied Probability* 12 (2002), 1299–1321, Theorem 7.
