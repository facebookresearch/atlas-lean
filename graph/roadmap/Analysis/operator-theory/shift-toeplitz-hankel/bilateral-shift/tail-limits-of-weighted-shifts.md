# What the two tails of a weighted shift determine

Let $(e_j)_{j\in\mathbb Z}$ be the standard basis of $\ell^2(\mathbb Z;\mathbb C)$. Fix bounded complex weights $w_j$ and define the forward shift by $Te_j=w_j e_{j+1}$. Equivalently $T=SD_w$, with $S$ the unweighted forward shift and $D_w$ diagonal multiplication by $w$.

- **Power norms and compactness.** For $m\ge1$, the operator norm of $T^m$ is $\sup_{j\in\mathbb Z}|w_j\cdots w_{j+m-1}|$. Compactness of $T$ is equivalent to $w_j\to0$ as $|j|\to\infty$.
- **Two tail limits.** Suppose the weights are positive real numbers. Write $L=\lim_{n\to\infty}w_{-n}$ and $R=\lim_{n\to\infty}w_n$, assuming both limits exist. If $T$ is invertible, its spectrum is

    $$
    \sigma(T)=\{\lambda\in\mathbb C:\min(L,R)\le |\lambda|\le\max(L,R)\}.
    $$

    The two ends play different roles for the point spectrum. If $R\le L$, every $\lambda$ with $R<|\lambda|<L$ is an eigenvalue, and no eigenvalue has modulus outside $[R,L]$. If $L<R$, the forward shift has no eigenvalues.
- **Coordinates.** For positive weights and a nonzero eigenvalue $\lambda$, set $P_n=\prod_{j=0}^{n-1}w_j$ and $Q_n=\prod_{j=-n}^{-1}w_j$. An eigenvector $x$ has $x_n=P_n x_0/\lambda^n$ and $x_{-n}=\lambda^n x_0/Q_n$ for $n\ge1$.
- **Paulin’s compact example.** Given $a,b\in\mathbb C$ with $0<|a|,|b|<1$, take $w_j=a^{|j|}$ at even indices and $w_j=b^{|j|}$ at odd indices. This shift has norm one, is compact, and has spectrum $\{0\}$ with no nonzero eigenvalue.

## Expansion

Separate the power norm, the two-tail compactness criterion, the eigenvector recurrence and the spectrum for limiting positive weights. Keep the distinction between spectral points and eigenvalues, including on the boundary circles.

## Depends on

- [Bilateral translation on square-summable integer sequences](bilateral-shift-clm.md)
- [Diagonal multiplication on a square-summable family](../../integral-and-multiplication/diagonal-operators/diagonal-clm.md)
- [Eigenvalues of a linear map](../../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/eigenvalues.md)

## Proof depends on

- [Inverse translation](bilateral-backward-clm.md)
- [Compactness of a diagonal operator is decay outside finite sets](../../integral-and-multiplication/diagonal-operators/is-compact-operator-diagonal-clm-iff.md)
- [Spectral radius from the norms of powers](../../../operator-algebras/banach-algebras-and-functional-calculus/spectral-radius-formula.md)
- [Fredholm alternative for compact operators and nonzero scalars](../../compact-and-fredholm/riesz-schauder-theory/fredholm-alternative.md)
- [Zero in the spectrum of an infinite-dimensional compact operator](../../compact-and-fredholm/spectrum-of-compact-operators/zero-mem-spectrum-of-is-compact-operator.md)

## Sources

- Emma D’Aniello and Martina Maiuriello, [*On the spectrum of weighted shifts*](https://link.springer.com/content/pdf/10.1007/s13398-022-01328-z.pdf), *RACSAM* 117 (2023), article 4. In the published numbering: §2.2, Remark 2.8, p. 4, and Propositions 2.11–2.12, pp. 5–6; §3.2, Proposition 3.5, p. 12 (the proof computes the coordinates assuming both tail limits exist; we derive them here for arbitrary positive weights from the same recurrence), and Proposition 3.6, p. 15. The point-spectrum statements here are for the forward shift.
- Frédéric Paulin, [*Compléments de théorie spectrale et d’analyse harmonique*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_magistere2.pdf#page=140), Paris-Sud / Paris-Saclay, 2018–19. E.35, p. 140, and its solution, pp. 167–168, give the alternating example; Proposition 1.36(4–5), pp. 39–41, treats spectra of compact operators.
