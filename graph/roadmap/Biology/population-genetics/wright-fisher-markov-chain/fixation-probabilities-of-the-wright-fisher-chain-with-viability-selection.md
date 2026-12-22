# Fixation probabilities of the Wright–Fisher chain with diploid viability selection

Let $N \ge 1$, and let the genotypes $AA$, $Aa$ and $aa$ have viabilities $w_{AA} > 0$, $w_{Aa} \ge 0$ and
$w_{aa} > 0$ (the hypotheses $w_{AA} > 0$ and $w_{aa} > 0$ are added here). The state
$i \in \{0, 1, \dots, 2N\}$ is the number of copies of $A$ among the $2N$ genes of $N$ diploid adults. With
$p = i/(2N)$, the gametes of the adults, a fraction $p$ of which carry $A$, unite at random into zygotes in
Hardy–Weinberg proportions, the zygotes undergo viability selection, and $N$ adults are drawn at random from the
infinitely many survivors, so that the numbers $n_1$, $n_2$, $n_3$ of $AA$, $Aa$ and $aa$ adults, with
$n_1 + n_2 + n_3 = N$, have the trinomial probabilities

$$P_i(n_1, n_2, n_3) = \frac{N!}{n_1!\,n_2!\,n_3!}\Bigl(\frac{p^2w_{AA}}{\bar w}\Bigr)^{n_1}\Bigl(\frac{2p(1 - p)w_{Aa}}{\bar w}\Bigr)^{n_2}\Bigl(\frac{(1 - p)^2w_{aa}}{\bar w}\Bigr)^{n_3},$$

where $\bar w = p^2w_{AA} + 2p(1 - p)w_{Aa} + (1 - p)^2w_{aa}$ and $0^0 = 1$. The next state is
$j = 2n_1 + n_2$, so that the probability of $j$ copies in the next generation, given $i$ copies in the present
one, is

$$P(j \mid i) = \sum_{k = 0}^{j/2} P_i(k,\ j - 2k,\ N - j + k), \qquad 0 \le i, j \le 2N,$$

where $k$ runs over the integers from $0$ to $j/2$, and a term with a negative argument, which no choice of $N$
adults gives, is $0$ (a reading the page adds). The matrix with entries $P(j \mid i)$ in row $i$ and column $j$ is a
[stochastic matrix](../../../Probability/markov-chains/stationary-laws-reversibility-and-absorption-in-finite-chains/kolmogorov-s-criterion-for-reversibility/stochastic-matrix.md)
on $\{0, 1, \dots, 2N\}$, the transition matrix of a
[Markov chain](../../../Probability/markov-chains/stationary-laws-reversibility-and-absorption-in-finite-chains/finite-markov-chains/is-finite-markov-chain.md) for the number of
copies of $A$, in which $0$ and $2N$ are absorbing: $P(0 \mid 0) = P(2N \mid 2N) = 1$. Let $u_i$ be the probability
that $A$ is eventually fixed when the chain starts with $i$ copies (Felsenstein's $u_i$); for $0 < i < 2N$ it is
the absorption probability $b_{i,2N}$ of Grinstead and Snell (Theorem 11.6). Then

$$u_i = \sum_{j = 0}^{2N} P(j \mid i)\,u_j \quad (0 \le i \le 2N), \qquad u_0 = 0, \qquad u_{2N} = 1,$$

and $u$ is the only real vector with these properties: the $2N - 1$ linear equations
$x_i = \sum_{j = 0}^{2N} P(j \mid i)\,x_j$, $1 \le i \le 2N - 1$, in the unknowns $x_1, \dots, x_{2N - 1}$, with
$x_0 = 0$ and $x_{2N} = 1$, have exactly one solution, $x_i = u_i$.

## Depends on

- [Stochastic matrix](../../../Probability/markov-chains/stationary-laws-reversibility-and-absorption-in-finite-chains/kolmogorov-s-criterion-for-reversibility/stochastic-matrix.md)
- [Finite-state Markov chain with a given transition matrix](../../../Probability/markov-chains/stationary-laws-reversibility-and-absorption-in-finite-chains/finite-markov-chains/is-finite-markov-chain.md)

## Proof depends on

- [Geometric tail and finite mean of the absorption time](../../../Probability/markov-chains/stationary-laws-reversibility-and-absorption-in-finite-chains/finite-markov-chains/geometric-tail-of-the-absorption-time.md)
- [Dirichlet equation for absorption probabilities](../../../Probability/markov-chains/stationary-laws-reversibility-and-absorption-in-finite-chains/finite-markov-chains/dirichlet-equation-for-absorption-probabilities.md)

## Proof sketch

Derived here, except where Grinstead and Snell or the linked pages are cited. Let $Z = \{0, 2N\}$, the set
called $A$ on the linked pages; it is closed because both of its states are absorbing. Let
$T$ be the first time at which the chain is in $Z$. By the derived facts in the expansion below, every state
$0 < i < 2N$ moves to $2N$ in one step with positive probability, so $T$ is finite with positive probability
from every state outside $Z$, and hence almost surely from every state, by the page "Geometric tail and finite
mean of the absorption time". Since both states of $Z$ are absorbing, the allele $A$ is eventually fixed exactly
when $X_T = 2N$, so $u_i$ is the probability that the first state visited in $Z$ is $2N$. With $B = \{2N\}$, the
page "Dirichlet equation for absorption probabilities" gives that $u$ is the
unique function on $\{0, 1, \dots, 2N\}$ with $u_i = \sum_j P(j \mid i)\,u_j$ for $0 < i < 2N$, $u_0 = 0$ and
$u_{2N} = 1$, which is the uniqueness of the statement. At $i = 0$ and $i = 2N$ the equations hold because those
states are absorbing.

Grinstead and Snell give the same for absorbing chains (Definition 11.1), whose transient states here are
$0 < i < 2N$: with $Q$ the restriction of the matrix to them and $r_i = P(2N \mid i)$, the absorption
probabilities in $2N$ are $(I - Q)^{-1}r$ (Theorem 11.6), where $I - Q$ is invertible (Theorem 11.4), so they
are the only solution of $u = Qu + r$; conditioning on the first generation gives the same equations
(Exercise 34 of Section 11.2).

## Remarks

The equations are Felsenstein's (VII-73), with his boundary values $u_0 = 0$ and $u_{2N} = 1$ (p. 322). He says
that with these, (VII-73) specifies $2N - 1$ equations in $2N - 1$ unknowns, which can be solved numerically, and
that no algebraic expression for their solution in terms of $N$ and the viabilities is known (p. 322); he does
not state that they have exactly one solution. The hypotheses $w_{AA} > 0$ and $w_{aa} > 0$ are added here; they
exclude the source's example with $w_{AA} = w_{aa} = 0$, in which only heterozygotes survive, all $N$ adults are
$Aa$, and sampling does not alter the gene frequency from $0.5$ (p. 321).

Sampling $N$ adults is not the same as sampling $2N$ genes from the survivors: if the zygotes had not undergone a
round of selection, the two would be the same, but selection can take the survivors out of Hardy–Weinberg
proportions (Felsenstein, p. 321). For multiplicative viabilities $w_{AA} = (1 + s)^2$, $w_{Aa} = 1 + s$,
$w_{aa} = 1$, Felsenstein notes that the presence or absence of $A$ in the two genes of an individual is still
independent (p. 325). He also says that when selection is multiplicative, sampling $N$ adults is exactly the same
as sampling $2N$ genes, no selection at all being a case of multiplicative fitnesses (p. 335).

Felsenstein goes on to approximate $u_i$ by $U(i/(2N))$, where $U$ solves the Kolmogorov backward equation
$M(p)U'(p) + \frac12V(p)U''(p) = 0$ with $U(0) = 0$ and $U(1) = 1$, (VII-74)–(VII-85), obtained by replacing
$U(p + \Delta p)$ by the first three terms of its Taylor series, (VII-75), and assuming a large population and
small selection coefficients; he calls the derivation heuristic and refers, for a formal treatment, to Ewens
(2004), Section 4.5, as he cites it (pp. 322–324). The statement contains no approximation.

## Expansion

The following are derived here, not stated in the sources.

- The row sums of the matrix are $1$: each triple $(n_1, n_2, n_3)$ with $n_1 + n_2 + n_3 = N$ contributes to
  exactly one $j$, namely $j = 2n_1 + n_2$, and the three post-selection genotype frequencies sum to $1$, so the
  multinomial theorem applies. For $i = 0$ the post-selection frequencies are $(0, 0, 1)$, so $n_3 = N$ and
  $j = 0$; for $i = 2N$ they are $(1, 0, 0)$, so $j = 2N$.
- In (VII-72) the terms with $k < j - N$ have a negative third argument, so the sum runs over
  $\max(0, j - N) \le k \le \lfloor j/2 \rfloor$.
- (VII-71) needs $\bar w > 0$, which at $i = 0$ and $i = 2N$ means $w_{aa} > 0$ and $w_{AA} > 0$; for
  $0 < i < 2N$, $\bar w \ge p^2w_{AA} > 0$. In the source's example with $w_{AA} = w_{aa} = 0$, $\bar w = 0$ at
  $i = 0$ and $i = 2N$.
- $P(2N \mid i) = (p^2w_{AA}/\bar w)^N > 0$ for $0 < i < 2N$, so the chain is absorbing in the sense of Grinstead
  and Snell's Definition 11.1.
- Since $2N$ is absorbing, $P^{(n)}(2N \mid i)$, the entry of the $n$-th power of the matrix, is the probability
  that $A$ has been fixed by generation $n$; it is nondecreasing in $n$ and at most $1$, so
  $u_i = \lim_{n \to \infty} P^{(n)}(2N \mid i)$. Letting $n \to \infty$ in
  $P^{(n+1)}(2N \mid i) = \sum_j P(j \mid i)\,P^{(n)}(2N \mid j)$ gives the equations again.
- Uniqueness also follows directly: the difference $d$ of two solutions vanishes at $0$ and $2N$, and if $|d_{i^*}|$
  is the largest of the $|d_i|$, then $|d_{i^*}| \le (1 - P(2N \mid i^*))\,|d_{i^*}|$, so $d = 0$.
- From Felsenstein's statement on p. 335, quoted in the remarks: for the multiplicative viabilities above, row
  $i$ is the binomial law with $2N$ trials and success probability $p(1 + s)/(1 + sp)$, and with all three
  viabilities equal the matrix is the [neutral Wright–Fisher transition matrix](wright-fisher.md) with $M = 2N$.
  More generally, row $i$ is the binomial law with $2N$ trials for every $i$ exactly when
  $w_{Aa}^2 = w_{AA}w_{aa}$.

## Sources

- J. Felsenstein, *Theoretical Evolutionary Genetics* (GENOME 562 course text, University of Washington, version of December 2019), <https://felsenst.github.io/pgbook/pgbook.pdf>, Section VII.8 "The Diffusion Approximation to Fixation Probabilities": "The Wright-Fisher model with selection", pp. 320–321, (VII-71) and (VII-72), with $P(j \mid i)$ the probability of $j$ copies in the next generation given $i$ copies, and the comparison of sampling $N$ adults with sampling $2N$ genes; "Exact fixation probabilities", p. 322, the fixation probabilities $u_i$, (VII-73) and the boundary values $u_0 = 0$ and $u_{2N} = 1$ ("When there are no copies of A present, the gene cannot fix", "When all genes in the population are A, the gene has already fixed"); "The diffusion approximation", pp. 322–324, (VII-74)–(VII-85); "A specific case", pp. 324–325, the independence of the two genes of an individual under multiplicative fitnesses; Section VII.9 "Approximation to Equilibrium Distributions", p. 335, where the same computation of transition probabilities, with steps for mutation and migration added on p. 334, is called a "Markov process", and where sampling $N$ adults is "exactly the same as sampling $2N$ genes" when selection is multiplicative.
- C. M. Grinstead and J. L. Snell, *Introduction to Probability*, 2nd revised edition, American Mathematical Society (1997), Section 11.2 "Absorbing Markov Chains": Definition 11.1 (absorbing chains), Theorem 11.3 ($Q^n \to 0$), Theorem 11.4 (the fundamental matrix $(I - Q)^{-1}$), Theorem 11.6 (the absorption probabilities are $(I - Q)^{-1}R$) and Exercise 34 (the first-step equations); numbers as in the freely distributed version of 4 July 2006, <https://math.dartmouth.edu/~prob/prob/prob.pdf>.
