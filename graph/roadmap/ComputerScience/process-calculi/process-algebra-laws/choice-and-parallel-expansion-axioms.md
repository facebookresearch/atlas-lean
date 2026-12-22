# Choice and parallel expansion axioms for finite CCS

Let $D$ be a nonempty finite set of names. The action set $M$ consists of $D$, a disjoint copy $\bar D$ of conames and a separate action $\tau$. Two actions are complementary exactly when one is a name and the other its coname. In particular, $\tau$ has no complement.

The schemas use the inactive process $\mathbf{0}$, prefixing $\mu.p$ by $\mu \in M$, choice $p+q$ and parallel composition $p \mid q$. Process terms are built from process variables with these four operators, and those without variables are the finite CCS processes over $M$. In a ground instance, each of the process variables $x,y,z,x_i,y_j$ is replaced throughout by a finite CCS process.

The choice axioms (A0) to (A3) are

$$
\begin{aligned}
x+\mathbf{0}&=x, & x+y&=y+x,\\
(x+y)+z&=x+(y+z), & x+x&=x.
\end{aligned}
$$

For the expansion schema (ELC3), take two finite sums of prefixes

$$
u=\sum_{i=1}^{m}\mu_i.x_i,\qquad v=\sum_{j=1}^{n}\nu_j.y_j,
$$

where $m,n$ are nonnegative integers and all $\mu_i,\nu_j$ belong to $M$. A sum of one term is that term, a longer sum is bracketed to the right, $\sum_{i=1}^{m}\mu_i.x_i=\mu_1.x_1+\sum_{i=2}^{m}\mu_i.x_i$, and the empty sum is $\mathbf{0}$. The sum over $C$ below takes its pairs in lexicographic order. Let $C$ consist of the index pairs $(i,j)$ for which $\mu_i$ and $\nu_j$ are complementary. The parallel expansion schema is

$$
u \mid v =
\sum_{i=1}^{m}\mu_i.(x_i \mid v)
+ \sum_{j=1}^{n}\nu_j.(u \mid y_j)
+ \sum_{(i,j)\in C}\tau.(x_i \mid y_j).
$$

## Background

- [Expansion law for the parallel composition of two finite sums](../expansion-law-and-head-normal-forms-in-ccs/parallel-sum-bisimilar-expansion.md)

## Depends on

- [CCS labels](../calculus-of-communicating-systems/label.md)
- [Complementary labels](../calculus-of-communicating-systems/complementary.md)
- [Finite CCS processes](../calculus-of-communicating-systems/process.md)

## Sources

- L. Aceto, V. Castiglioni, A. Ingólfsdóttir, B. Luttik and M. R. Pedersen, "On the axiomatisability of parallel composition", *Logical Methods in Computer Science* 18(1):15, 2022, <https://arxiv.org/abs/2102.11166v5> (the journal version), §2.1 (p. 15:4, the language with prefixing, choice, $\mathbf{0}$ and parallel composition), §2.3 and Table 3 (p. 15:6, axioms A0 to A3 and substitution instances), and §7 with Table 12 (pp. 15:39–15:40, complementary actions, the action $\tau$, the empty sum and the schema ELC3).
