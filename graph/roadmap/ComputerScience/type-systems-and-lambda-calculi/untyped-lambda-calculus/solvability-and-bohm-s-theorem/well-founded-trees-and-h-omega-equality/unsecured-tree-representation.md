# Representing a Π¹₁ predicate by its unsecured trees

Let $P$ be a lightface $\Pi^1_1$ predicate on $\mathbb N$. There is a recursive relation $R$ on sequence
codes and numbers such that

$$
P(n)\quad\Longleftrightarrow\quad \forall f:\mathbb N\to\mathbb N\;\exists m\in\mathbb N\;R(f{\upharpoonright}m,n).
$$

Here $f{\upharpoonright}m$ codes $(f(0),\ldots,f(m-1))$, empty for $m=0$. Let $T_n$ consist of the
$n$-unsecured sequences: $s$ belongs to $T_n$ exactly when $R(t,n)$ fails for **every proper initial
segment** $t$ of $s$. Membership in $T_n$ is recursive uniformly in $n$, and $P(n)$ holds exactly when
$T_n$ is well founded.

## Depends on

- [Analytical hierarchy](../../../../../TheoryOfComputation/degrees-and-hierarchies/analytical-hierarchy/analytical-hierarchy.md)
- [Well-founded recursive trees of finite sequences](recursive-trees.md)

## Proof depends on

None.

## Sources

- B. Intrigila and R. Statman, “Solution of a Problem of Barendregt on Sensible λ-Theories”, *Logical Methods in Computer Science* 2(4:5) (2006), [published text (arXiv:cs/0609080v2)](https://arxiv.org/pdf/cs/0609080v2), §8, pp. 12–13, immediately before Theorem 8.1.
- W. Dean and A. Naibo, [“Recursive Functions”](https://plato.stanford.edu/archives/fall2024/entries/recursive-functions/), *Stanford Encyclopedia of Philosophy*, Fall 2024, §3.6, Proposition 3.11 and the construction immediately following it.
