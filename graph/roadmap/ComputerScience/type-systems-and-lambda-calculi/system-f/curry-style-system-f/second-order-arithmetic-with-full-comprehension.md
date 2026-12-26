# Second-order arithmetic with full comprehension

The theory $\mathsf{Z}_2$ uses classical two-sorted logic in the language
$\mathcal L_2$ of second-order arithmetic. Its axioms are the following
formulas with all free variables universally quantified. Here $m,n$ are
number variables and $X$ is a set variable.

**Arithmetic.**

$$
\begin{aligned}
n+1 &\ne 0, & m+1=n+1 &\ \to\ m=n, \\
m+0 &= m, & m+(n+1) &= (m+n)+1, \\
m\times 0 &= 0, & m\times(n+1) &= (m\times n)+m, \\
\neg(m<0)&, & m<n+1 &\ \leftrightarrow\ (m<n\lor m=n).
\end{aligned}
$$

**Induction.**

$$
\bigl(0\in X\land \forall n\,(n\in X\to n+1\in X)\bigr)
\to \forall n\,(n\in X).
$$

**Comprehension.** For each $\mathcal L_2$-formula $\varphi(n)$ in which
$X$ does not occur free, allowing parameters of both sorts and quantifiers
of both sorts, include

$$
\exists X\,\forall n\,(n\in X\leftrightarrow \varphi(n)).
$$

## Depends on

- [Language of second-order arithmetic](language-of-second-order-arithmetic.md)

## Sources

- B. Eastaugh, [*Reverse Mathematics*](https://plato.stanford.edu/archives/fall2025/entries/reverse-mathematics/#SecoOrdeAritSubs), Stanford Encyclopedia of Philosophy, Fall 2025 edition, §§2.1–2.3, especially the axioms at the start of §2.3.
