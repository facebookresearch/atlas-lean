# Identity-by-descent recursion of the finite island model

Let $d \ge 2$ demes each hold $N \ge 1$ diploid individuals, so $2N$ gene copies. In each generation,
reproduction within each deme follows the
[Wright–Fisher model](../wright-fisher-markov-chain/wright-fisher.md), each gene copy of the deme's next generation
being a copy of a uniformly chosen gene copy of the deme, independently; then migration follows, after which a
gene copy of deme $i$ came from deme $i$ with probability $1 - m$ and from each other deme with probability
$m/(d - 1)$, independently for distinct gene copies, where $0 \le m \le 1$. Let $F_0(t)$ and $F_1(t)$ be the
probabilities that two distinct gene copies of generation $t$, taken from one deme or from two different
demes respectively, are identical by descent relative to generation $0$, so that $F_0(0) = F_1(0) = 0$. Let

$$s_0 = (1 - m)^2 + \frac{m^2}{d - 1}, \qquad s_1 = \frac{2m(1 - m)}{d - 1} + \frac{m^2 (d - 2)}{(d - 1)^2}$$

be the probabilities that two distinct gene copies from one deme, and from two different demes, were in the
same deme before migration, and let $F^*(t) = \frac{1}{2N} + \bigl(1 - \frac{1}{2N}\bigr) F_0(t)$. Then for
every $t \ge 0$

$$F_0(t + 1) = s_0 F^*(t) + (1 - s_0) F_1(t), \qquad F_1(t + 1) = s_1 F^*(t) + (1 - s_1) F_1(t).$$

Equivalently, the non-identities $h_k(t) = 1 - F_k(t)$ satisfy
$(h_0(t + 1), h_1(t + 1))^{\top} = A\,(h_0(t), h_1(t))^{\top}$ with $a = 1/(2N)$ and

$$A = \begin{pmatrix} s_0 (1 - a) & 1 - s_0 \\ s_1 (1 - a) & 1 - s_1 \end{pmatrix}.$$

When $m = (d - 1)/d$, $s_0 = s_1 = 1/d$, $F_0(t) = F_1(t)$ for every $t$, and
$1 - F_0(t + 1) = \bigl(1 - \frac{1}{2dN}\bigr)(1 - F_0(t))$, the recursion of one Wright–Fisher population
of $dN$ diploid individuals.

## Remarks

In Latter's notation $m' = md/(d - 1)$, which runs over $[0, 1]$ as $m$ runs over $[0, (d - 1)/d]$, the
coefficients are $1 - s_0 = m(2 - m')$ and $s_0 - s_1 = (1 - m')^2$, and the recursion is his (9) and (10) with
no mutation, written for the expected heterozygosities within and between populations, which are proportional
to $h_0$ and $h_1$; $m' = 1$ is the panmixia of all $dN$ individuals. Whitlock and Barton's recursion allows
any migration matrix, and so $m$ up to $1$. As $d \to \infty$ with $m$ fixed, $s_0 \to (1 - m)^2$ and
$s_1 \to 0$; with $F_1 = 0$ the first equation then becomes the
[identity-by-descent recursion of Wright's island model](island-step.md) with $M = 2N$, as Latter notes for
his equations (p. 149).

## Proof sketch

Two distinct gene copies after migration, in demes $i$ and $j$, were before migration in demes $k$ and $l$
with probability $m_{ik} m_{jl}$, where $m_{ii} = 1 - m$ and $m_{ik} = m/(d - 1)$ for $k \ne i$; so they were
in one deme with probability $\sum_k m_{ik} m_{jk}$, which is $s_0$ when $i = j$ and $s_1$ when $i \ne j$.
Two distinct gene copies of one deme after reproduction are copies of one parental gene copy with probability
$1/(2N)$ and otherwise copies of two distinct ones, identical by descent with probability $F_0(t)$; two gene
copies of different demes are identical with probability $F_1(t)$. This is Whitlock and Barton's (3), (4a) and
(4b) for this migration matrix. When $m = (d - 1)/d$, every $m_{ik}$ is $1/d$, so the two equations coincide
from $t = 0$ on, and $F_0(t + 1) = F_0(t) + (1 - F_0(t))/(2dN)$.

## Depends on

- [Neutral Wright–Fisher transition matrix](../wright-fisher-markov-chain/wright-fisher.md)

## Sources

- M. C. Whitlock and N. H. Barton, "The effective size of a subdivided population", *Genetics* 146 (1997),
  427–441, <https://doi.org/10.1093/genetics/146.1.427>, p. 430, equations (3), (4a) and (4b) (identities by
  descent after Wright–Fisher reproduction within demes followed by migration with an arbitrary migration
  matrix, relative to generation $0$, p. 428).
- B. D. H. Latter, "The island model of population differentiation: a general solution", *Genetics* 73 (1973),
  147–157, <https://doi.org/10.1093/genetics/73.1.147>, Section 1, pp. 148–149, equations (1) and (7)–(10)
  ($k$ populations of $N$ diploids exchanging a proportion $m/(k - 1)$ of gametes with each other population,
  $0 \le m \le (k - 1)/k$; $m' = 1$ is panmixia of all $Nk$ individuals).
