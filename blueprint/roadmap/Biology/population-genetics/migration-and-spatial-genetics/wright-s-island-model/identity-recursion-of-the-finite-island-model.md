# Identity-by-descent recursion of the finite island model

Let $d \ge 2$ demes each hold $N \ge 1$ diploid individuals, so $2N$ gene copies. In each generation,
reproduction within each deme follows the
[Wright–Fisher model](../../genetic-drift-and-discrete-models/wright-fisher-markov-chain/wright-fisher.md), each gene copy of the deme's next generation
being a copy of a uniformly chosen gene copy of the deme, independently; then migration follows, after which a
gene copy of deme $i$ came from deme $i$ with probability $1 - m$ and from each other deme with probability
$m/(d - 1)$, independently for distinct gene copies, where $0 \le m \le (d - 1)/d$. Let $F_0(t)$ and $F_1(t)$
be the probabilities that two distinct gene copies of generation $t$, taken from one deme or from two
different demes respectively, are identical by descent relative to generation $0$, so that
$F_0(0) = F_1(0) = 0$. Let $m' = md/(d - 1)$, so that $0 \le m' \le 1$, and let
$F^*(t) = \frac{1}{2N} + \bigl(1 - \frac{1}{2N}\bigr) F_0(t)$. Then for every $t \ge 0$

$$F_0(t + 1) = F^*(t) - m(2 - m')\bigl(F^*(t) - F_1(t)\bigr), \qquad
F_0(t + 1) - F_1(t + 1) = (1 - m')^2 \bigl(F^*(t) - F_1(t)\bigr).$$

When $m = (d - 1)/d$, so that $m' = 1$, the model is the panmixia of all $dN$ individuals.

## Remarks

Latter writes these recursions for the expected frequencies of heterozygotes within populations and in hybrid
populations, $H$ and $H_B$: they are his (9) and (10) with mutation rate $\mu = 0$ (his range of mutation
rates, $0 \le \mu \le 1$, includes $\mu = 0$, p. 148), after the random sampling of $2N$ gametes in each
population, (7) and (8). He notes that identical recurrence relations hold for coefficients of kinship, and
that for $k$ indefinitely large and $\mu = 0$ his (9) and (10) are equivalent to Wright's recurrence
$F' = (1 - m)^2\bigl[\frac{1}{2N} + \bigl(1 - \frac{1}{2N}\bigr)F\bigr]$ (p. 149); compare the
[identity-by-descent recursion of Wright's island model](island-step.md).

## Proof sketch

Latter obtains (7)–(10) from the two steps of a generation: the random sampling of $2N$ gametes in each
population, which gives (7) and (8), then mutation and migration, which give (9) and (10). Whitlock and
Barton's (3), (4a) and (4b) give the same two steps for identities by descent, Wright–Fisher reproduction
within demes followed by migration, for any migration matrix.

## Expansion

The following is derived here and is not stated in this form by the sources.

- Let $s_0 = 1 - m(2 - m')$ and $s_1 = s_0 - (1 - m')^2$. Then
  $s_0 = (1 - m)^2 + m^2/(d - 1)$ and $s_1 = 2m(1 - m)/(d - 1) + m^2 (d - 2)/(d - 1)^2$: in Whitlock and
  Barton's (3), with $m_{ii} = 1 - m$ and $m_{ik} = m/(d - 1)$ for $k \ne i$, two distinct gene copies after
  migration, in demes $i$ and $j$, were in one deme before migration with probability
  $\sum_k m_{ik} m_{jk}$, which is $s_0$ when $i = j$ and $s_1$ when $i \ne j$. The recursion reads
  $F_0(t + 1) = s_0 F^*(t) + (1 - s_0) F_1(t)$ and $F_1(t + 1) = s_1 F^*(t) + (1 - s_1) F_1(t)$.
- In Whitlock and Barton's form (1), the non-identities $h_k(t) = 1 - F_k(t)$ satisfy
  $(h_0(t + 1), h_1(t + 1))^{\top} = A\,(h_0(t), h_1(t))^{\top}$ with $a = 1/(2N)$ and

    $$A = \begin{pmatrix} s_0 (1 - a) & 1 - s_0 \\ s_1 (1 - a) & 1 - s_1 \end{pmatrix}.$$

- The same computation from (3), (4a) and (4b) gives the recursion for $(d - 1)/d < m \le 1$ as well.
- When $m = (d - 1)/d$, $s_0 = s_1 = 1/d$, so $F_0(t) = F_1(t)$ for every $t$ and
  $1 - F_0(t + 1) = \bigl(1 - \frac{1}{2dN}\bigr)(1 - F_0(t))$, the recursion of one Wright–Fisher population
  of $dN$ diploid individuals.

## Depends on

- [Neutral Wright–Fisher transition matrix](../../genetic-drift-and-discrete-models/wright-fisher-markov-chain/wright-fisher.md)

## Sources

- B. D. H. Latter, "The island model of population differentiation: a general solution", *Genetics* 73 (1973),
  147–157, <https://doi.org/10.1093/genetics/73.1.147>, Section 1, pp. 148–149, equations (1) and (7)–(10)
  ($k$ populations of $N$ diploids, each receiving a proportion $m/(k - 1)$ of its gametes from each other
  population, $0 \le m \le (k - 1)/k$; $m' = mk/(k - 1)$, with $m' = 1$ the panmixia of all $Nk$ individuals;
  the remarks on coefficients of kinship and on $k$ indefinitely large, p. 149).
- M. C. Whitlock and N. H. Barton, "The effective size of a subdivided population", *Genetics* 146 (1997),
  427–441, <https://doi.org/10.1093/genetics/146.1.427>, p. 428, equation (1) (identities by descent
  relative to generation $0$, and their linear recursion), and p. 430, equations (3), (4a) and (4b)
  (Wright–Fisher reproduction within demes followed by migration, with any migration matrix).
