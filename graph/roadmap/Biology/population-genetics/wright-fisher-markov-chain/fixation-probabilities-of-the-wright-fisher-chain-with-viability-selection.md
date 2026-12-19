# Fixation probabilities of the Wright–Fisher chain with diploid viability selection

Let $N \ge 1$, and let the genotypes $AA$, $Aa$ and $aa$ have [viabilities](viabilities.md) $w_{AA} > 0$, $w_{Aa} \ge 0$ and
$w_{aa} > 0$. The state
$i \in \{0, 1, \dots, 2N\}$ is the number of copies of $A$ among the $2N$ genes of $N$ diploid adults. With
$p = i/(2N)$, the gametes of the adults, a fraction $p$ of which carry $A$, unite at random into zygotes in
Hardy–Weinberg proportions, the zygotes undergo viability selection, and $N$ adults are drawn at random from the
infinitely many survivors, so that the numbers $n_1$, $n_2$, $n_3$ of $AA$, $Aa$ and $aa$ adults, with
$n_1 + n_2 + n_3 = N$, have the [trinomial probabilities](trinomial-prob.md)

$$P_i(n_1, n_2, n_3) = \frac{N!}{n_1!\,n_2!\,n_3!}\Bigl(\frac{p^2w_{AA}}{\bar w}\Bigr)^{n_1}\Bigl(\frac{2p(1 - p)w_{Aa}}{\bar w}\Bigr)^{n_2}\Bigl(\frac{(1 - p)^2w_{aa}}{\bar w}\Bigr)^{n_3},$$

where $\bar w = p^2w_{AA} + 2p(1 - p)w_{Aa} + (1 - p)^2w_{aa}$ and $0^0 = 1$. The next state is
$j = 2n_1 + n_2$, so that the probability of $j$ copies in the next generation, given $i$ copies in the present
one, is the [transition probability](transition-prob.md)

$$P(j \mid i) = \sum_{k = 0}^{\lfloor j/2\rfloor} P_i(k,\ j - 2k,\ N - j + k), \qquad 0 \le i, j \le 2N,$$

where a term with $N - j + k < 0$ is $0$. The matrix with entries $P(j \mid i)$ in row $i$ and column $j$, the [Wright–Fisher chain with viability selection](viability-wf.md), is a
[stochastic matrix](../../../Probability/markov-chains/kolmogorov-s-criterion-for-reversibility/stochastic-matrix.md)
on $\{0, 1, \dots, 2N\}$, the transition matrix of a
[Markov chain](../../../Probability/markov-chains/finite-markov-chains/is-finite-markov-chain.md) for the number of
copies of $A$. Let $u_i$, the [fixation probability](fixation-prob.md) from $i$ copies (Felsenstein's $u_i$), be the limit as $t \to \infty$ of the entry in row $i$ and column $2N$ of the $t$-th power of this matrix. Then

$$u_i = \sum_{j = 0}^{2N} P(j \mid i)\,u_j \quad (0 \le i \le 2N), \qquad u_0 = 0, \qquad u_{2N} = 1,$$

and $u$ is the only real vector with these properties: the $2N - 1$ linear equations
$x_i = \sum_{j = 0}^{2N} P(j \mid i)\,x_j$, $1 \le i \le 2N - 1$, in the unknowns $x_1, \dots, x_{2N - 1}$, with
$x_0 = 0$ and $x_{2N} = 1$, have exactly one solution, $x_i = u_i$.

## Sources

- J. Felsenstein, *Theoretical Evolutionary Genetics* (GENOME 562 course text, University of Washington, version of December 2019), <https://felsenst.github.io/pgbook/pgbook.pdf>, Section VII.8, “The Wright-Fisher model with selection,” pp. 320–321, (VII-71)–(VII-72), and “Exact fixation probabilities,” p. 322, (VII-73) and the boundary values.
- C. M. Grinstead and J. L. Snell, *Introduction to Probability*, 2nd revised edition, American Mathematical Society (1997), Section 11.2 "Absorbing Markov Chains": Definition 11.1 (absorbing chains), Theorem 11.3 ($Q^n \to 0$), Theorem 11.4 (the fundamental matrix $(I - Q)^{-1}$), Theorem 11.6 (the absorption probabilities are $(I - Q)^{-1}R$) and Exercise 34 (the first-step equations); numbers as in the freely distributed version of 4 July 2006, <https://math.dartmouth.edu/~prob/prob/prob.pdf>.

The hypotheses $w_{AA} > 0$ and $w_{aa} > 0$ and the value $0$ of a term with $N - j + k < 0$ are added here; that the matrix is stochastic and the uniqueness of the solution are derived here.
