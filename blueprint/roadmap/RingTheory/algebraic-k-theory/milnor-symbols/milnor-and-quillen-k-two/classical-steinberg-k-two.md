# Classical Steinberg $K_2$

Let $A$ be an associative unital ring and let $n\ge 3$. The Steinberg group $\operatorname{St}_n(A)$ has generators $x_{ij}(a)$ for $a\in A$ and distinct $i,j\in\{1,\dots,n\}$. With the convention $[g,h]=ghg^{-1}h^{-1}$, its defining relations are

$$
x_{ij}(a)x_{ij}(b)=x_{ij}(a+b),
\qquad
[x_{ij}(a),x_{k\ell}(b)]=
\begin{cases}
1 & j\ne k\text{ and }i\ne\ell,\\
x_{i\ell}(ab) & j=k\text{ and }i\ne\ell,\\
x_{kj}(-ba) & j\ne k\text{ and }i=\ell.
\end{cases}
$$

No commutator relation of this form is imposed when $j=k$ and $i=\ell$. The stable group is $\operatorname{St}(A)=\operatorname{colim}_{n\ge 3}\operatorname{St}_n(A)$ under the inclusions of the index sets. The homomorphism $\operatorname{St}(A)\to E(A)$ sends $x_{ij}(a)$ to $1+aE_{ij}$, where $E_{ij}$ is the matrix unit. Classical $K_2(A)$ is its kernel.

## Construction

The matrix units satisfy $E_{ij}E_{k\ell}=\delta_{jk}E_{i\ell}$. Consequently the elementary matrices satisfy the displayed relations, with the coefficient order shown even for a noncommutative ring. Block stabilization preserves them. The induced stable map is surjective because its images generate $E(A)$.

## Depends on

- [The first algebraic K-group of a ring](../../constructions/ring-k-one.md)

## Sources

- Weibel, *The K-book: An Introduction to Algebraic K-theory*, Graduate Studies in Mathematics 145 (2013) — [author-hosted edition](https://sites.math.rutgers.edu/~weibel/Kbook/Kbook.pdf), III Definitions 5.1–5.2, relations (5.1.2)–(5.1.3), and the elementary-matrix identities (1.3.1).
