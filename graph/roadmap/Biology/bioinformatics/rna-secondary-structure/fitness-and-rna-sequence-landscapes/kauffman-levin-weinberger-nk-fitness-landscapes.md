# Kauffman–Levin and Weinberger NK fitness landscape theorem

This node covers the probabilistic analysis of S. A. Kauffman and S. Levin (1987) and E. D. Weinberger (1991) for the tunably rugged $NK$ epistatic fitness landscape on the binary hypercube $\{0, 1\}^N$. In the $NK$ model, each locus $i \in \{1, \dots, N\}$ interacts epistatically with $K$ other loci ($0 \le K \le N - 1$), contributing an i.i.d. random fitness component $f_i(x_i, x_{i_1}, \dots, x_{i_K})$, and total fitness is $F(x) = \frac{1}{N}\sum_{i=1}^N f_i$. The foundational mathematical theorems establish:

1. *Exact autocorrelation function* (Weinberger, 1991): For random-neighbor epistasis, the spatial autocorrelation of $F$ at Hamming distance $d$ satisfies $\rho(d) = \prod_{j=0}^{d-1} \bigl(1 - \frac{K+1}{N-j}\bigr) \approx (1 - (K+1)/N)^d$, giving exact correlation length $\tau = N / (K + 1)$.
2. *Local-optima asymptotics* (Kauffman–Levin, 1987; Weinberger, 1991): For $K = 0$ (additive) there is almost surely a unique global maximum; for $K = N - 1$ (house-of-cards / uncorrelated) the expected number of local maxima is exactly $2^N / (N + 1)$; and for fixed $K$ as $N \to \infty$, the expected number of local maxima grows exponentially as $\Theta(2^N / N^{(K+1)/(K+2)})$ (with exact CLT for fitness values).

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Formal definition of the $NK$ fitness landscape on $\{0, 1\}^N$ under adjacent- and random-neighbor interaction schemes.
2. Exact derivation of the autocorrelation function $\rho(d)$ and Fourier–Walsh spectral power distribution by interaction order $p \le K + 1$.
3. Exact proof of the $K = 0$ uniqueness theorem, the $K = N - 1$ expected optima count $2^N / (N + 1)$, and asymptotic scaling of local optima for general $K$.

## Sources

- E. D. Weinberger, "Local properties of Kauffman's $N$-$k$ model: a tunably rugged energy landscape", *Physical Review A* 44 (1991), 6399–6413.
- S. A. Kauffman and S. Levin, "Towards a general theory of adaptive walks on rugged landscapes", *Journal of Theoretical Biology* 128 (1987), 11–45.
