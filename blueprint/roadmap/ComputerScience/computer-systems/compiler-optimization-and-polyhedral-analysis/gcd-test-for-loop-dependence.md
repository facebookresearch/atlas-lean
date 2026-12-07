# GCD test for affine loop dependence

An affine array dependence equation over integer loop indices admits an integer solution if and only if the greatest common divisor of its variable coefficients divides the constant term, giving an exact Diophantine necessary test for loop dependence.

Consider two scalar affine array subscript expressions $f_1(\vec{i}) = a_0 + \sum_{k=1}^d a_k i_k$ and $f_2(\vec{j}) = b_0 + \sum_{k=1}^d b_k j_k$ with integer coefficients $a_0, \dots, a_d, b_0, \dots, b_d \in \mathbb{Z}$ inside a $d$-deep [affine loop nest](affine-loop-nests-and-iteration-domains.md). The subscript collision equation $f_1(\vec{i}) = f_2(\vec{j})$ is the linear Diophantine equation

$$
\sum_{k=1}^d a_k i_k - \sum_{k=1}^d b_k j_k = b_0 - a_0.
$$

Let $g = \gcd(a_1, \dots, a_d, b_1, \dots, b_d) \in \mathbb{N}$ (with $\gcd(0, \dots, 0) = 0$, where $0 \mid c \iff c = 0$).

**Theorem (GCD Dependence Test).**

1. There exist unrestricted integer vectors $\vec{i}, \vec{j} \in \mathbb{Z}^d$ solving $f_1(\vec{i}) = f_2(\vec{j})$ if and only if $g \mid (b_0 - a_0)$.
2. Consequently, if $g \nmid (b_0 - a_0)$, then the [dependence polyhedron](array-data-dependence-and-distance-vectors.md) is empty and no data dependence exists between the two references (independence is guaranteed).
3. The converse fails in general when loop bounds are present: $g \mid (b_0 - a_0)$ does not guarantee a solution inside the bounded iteration domain $\mathcal{D}_S \times \mathcal{D}_T$ (for example, $2i + 1 = 2j + 1$ with $i \in [1, 5]$ and $j \in [6, 10]$ has $g = 2 \mid 0$ yet no solution in bounds).

## Proof sketch

Write the left-hand side as $\sum_{r=1}^{2d} c_r x_r$ with $c = (a_1, \dots, a_d, -b_1, \dots, -b_d) \in \mathbb{Z}^{2d}$. Since $g$ divides every $c_r$, every integer linear combination $\sum_r c_r x_r$ is a multiple of $g$, establishing necessity. Conversely, by Bézout's identity for $\mathbb{Z}$, there exist $u_1, \dots, u_{2d} \in \mathbb{Z}$ with $\sum_r c_r u_r = g$; multiplying by $(b_0 - a_0)/g \in \mathbb{Z}$ produces an integer solution in $\mathbb{Z}^{2d}$ (and when $g = 0$, every $c_r = 0$, so solutions exist iff $b_0 - a_0 = 0$). Since $\mathcal{D}_S \times \mathcal{D}_T \subseteq \mathbb{Z}^{2d}$, absence of an integer solution implies emptiness of the dependence polyhedron.

## Depends on

- [Array data dependence, dependence polyhedra, and distance vectors](array-data-dependence-and-distance-vectors.md)

## Proof depends on

- [Array data dependence, dependence polyhedra, and distance vectors](array-data-dependence-and-distance-vectors.md)

## Sources

- U. Banerjee, *Dependence Analysis for Supercomputing*, Kluwer Academic Publishers, 1988, [doi:10.1007/978-1-4684-6894-6](https://doi.org/10.1007/978-1-4684-6894-6), Chapter 5 (Linear Diophantine Equations) and Chapter 6 (Dependence Tests).
- R. Allen and K. Kennedy, *Optimizing Compilers for Modern Architectures*, Morgan Kaufmann, 2001, Section 3.3.3 (Multiple Induction-Variable Tests).
