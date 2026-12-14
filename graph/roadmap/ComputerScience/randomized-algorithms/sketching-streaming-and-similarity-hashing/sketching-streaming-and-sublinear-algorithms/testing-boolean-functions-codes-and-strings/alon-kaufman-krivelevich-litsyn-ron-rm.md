# Alon–Kaufman–Krivelevich–Litsyn–Ron: testing Reed–Muller codes

Alon, Kaufman, Krivelevich, Litsyn and Ron showed that whether a Boolean function on $n$ variables is a polynomial of degree at most $d$ over $\mathbb{F}_2$ can be tested with $O(1/\varepsilon + d\,4^d)$ queries, by checking that it sums to zero over the points of random affine cubes of dimension $d + 1$.

**Theorem (Alon–Kaufman–Krivelevich–Litsyn–Ron, 2005).** Let $n, d \ge 1$, let $f \colon \mathbb{F}_2^n \to \mathbb{F}_2$, and let $\mathrm{RM}(d, n)$ be the set of functions $\mathbb{F}_2^n \to \mathbb{F}_2$ given by polynomials of degree at most $d$; $f$ is *$\varepsilon$-far* from $\mathrm{RM}(d, n)$ if it differs from every member on at least $\varepsilon 2^n$ points. The *basic test* draws $x, y_1, \dots, y_{d+1} \in \mathbb{F}_2^n$ independently and uniformly at random (the $y_i$ may be linearly dependent, and the $2^{d+1}$ query points need not be distinct) and accepts if

$$
\sum_{S \subseteq \{1, \dots, d+1\}} f\Bigl(x + \sum_{i \in S} y_i\Bigr) = 0 ,
$$

the $(d+1)$-st discrete derivative of $f$ at $x$ in the directions $y_1, \dots, y_{d+1}$. Every member of $\mathrm{RM}(d, n)$ is accepted with probability $1$. For every $\varepsilon \in (0, 1]$, the tester that runs $O\bigl(\frac{1}{\varepsilon 2^{d}} + d\,2^{d}\bigr)$ independent basic tests, hence makes $O\bigl(\frac{1}{\varepsilon} + d\,4^{d}\bigr)$ queries, accepts every member of $\mathrm{RM}(d, n)$ with probability $1$ and rejects every $f$ that is $\varepsilon$-far from $\mathrm{RM}(d, n)$ with probability at least $2/3$. (If $d \ge n$ then $\mathrm{RM}(d, n)$ contains all functions and no function is $\varepsilon$-far.)

## Expansion

A function belongs to $\mathrm{RM}(d, n)$ if and only if all its $(d+1)$-st discrete derivatives vanish, which gives perfect completeness. For soundness the analysis generalizes the self-correction proof of the Blum–Luby–Rubinfeld linearity test: if the basic test rejects with small probability $\eta$, define $g(x)$ as the majority over random $y_1, \dots, y_{d+1}$ of the value at $x$ forced by the other $2^{d+1} - 1$ points of the cube; one shows that the majority is strong at every point, that $g$ has all $(d+1)$-st derivatives zero, hence $g \in \mathrm{RM}(d, n)$, and that $g$ is within distance $O(\eta)$ of $f$. Quantitatively the source shows that the rejection probability of one basic test is at least of order $\min\{2^{d}\varepsilon,\ 1/(d\,2^{d})\}$ for $\varepsilon$-far $f$, which yields the number of repetitions above. The source also proves a lower bound on the query complexity of testing $\mathrm{RM}(d, n)$ in a nondegenerate range of $d$, $n$ and $\varepsilon$, not stated on this page.

Key unstated prerequisites needed before this node is ready for formalization:

- Characterization of polynomials of degree at most $d$ over $\mathbb{F}_2$ by vanishing of all $(d+1)$-st discrete derivatives.
- The self-correction argument: a function passing the basic test with high probability is close to its majority-corrected version, which lies in the code.
- The quantitative rejection bound for a single basic test and the amplification by independent repetitions.

## Depends on

- [Reed–Muller code](../../../../../InformationTheory/error-correcting-codes/local-testing-and-decoding/reed-muller-codes-and-local-decoding/code-2.md)

## Proof depends on

- [Reed–Muller code](../../../../../InformationTheory/error-correcting-codes/local-testing-and-decoding/reed-muller-codes-and-local-decoding/code-2.md)

## Sources

- N. Alon, T. Kaufman, M. Krivelevich, S. Litsyn and D. Ron, “Testing Reed–Muller Codes”, *IEEE Transactions on Information Theory* 51(11) (2005), 4032–4039, [doi:10.1109/tit.2005.856958](https://doi.org/10.1109/tit.2005.856958) (main theorems).
