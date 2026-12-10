# What the two tails of a weighted shift determine

On $\ell^2(\mathbb Z,\mathbb C)$ let $Te_j=w_je_{j+1}$ for a bounded sequence of complex weights. Compactness asks whether the weights vanish at **both** ends of the integer line. Eigenvalues ask a different question: can a single solution of $w_jx_j=\lambda x_{j+1}$ be square-summable at both ends?

Suppose, for instance, that all weights are positive real numbers with distinct positive limits $L$ on the left and $R$ on the right. The full spectrum is the closed annulus between the circles of radii $L$ and $R$. Its interior consists entirely of eigenvalues if $L>R$, but contains no eigenvalue if $L<R$; in the latter case even the boundary circles contain none.

The sources establish the following, for $T=SD_w$, where $S$ translates the basis one step to the right and $D_w$ multiplies the coordinate at $j$ by $w_j$.

- $\|T^m\|=\sup_{j\in\mathbb Z}|w_j\cdots w_{j+m-1}|$ for each integer $m\ge1$.
- For arbitrary bounded complex weights, $T$ is compact if and only if $w_j\to0$ as $|j|\to\infty$.
- For strictly positive weights and $\lambda\ne0$, put $P_n=w_0\cdots w_{n-1}$ and $Q_n=w_{-n}\cdots w_{-1}$ for $n\ge1$. A solution of $Tx=\lambda x$ has $x_n=(P_n/\lambda^n)\,x_0$ and $x_{-n}=(\lambda^n/Q_n)\,x_0$, so $\lambda$ is an eigenvalue exactly when, for $x_0=1$, both sequences of coordinates are square-summable.
- If the weights are positive with limits $L=\lim_{n\to\infty}w_{-n}$ and $R=\lim_{n\to\infty}w_n$ and $T$ is invertible, the full spectrum is $\{\lambda:\min(L,R)\le|\lambda|\le\max(L,R)\}$.
- Under the same limit hypotheses, if $R\le L$, every $\lambda$ with $R<|\lambda|<L$ is an eigenvalue and every eigenvalue satisfies $R\le|\lambda|\le L$; if $L<R$, there is no eigenvalue.

## A compact example

Take nonzero complex $a,b$ of modulus less than one, with $w_j=a^{|j|}$ on even indices and $w_j=b^{|j|}$ on odd indices. Since $w_0=1$, the norm is one, although both tails vanish and the shift is compact. Its spectrum is $\{0\}$: on an infinite-dimensional space the spectrum of a compact operator consists of $0$ and the eigenvalues, and for $\lambda\ne0$ the eigenvalue equation makes the coordinates of a nonzero solution unbounded towards the left.

## Expansion

Derived here, not stated by the cited sources:

- Interchanging the two limits preserves the full spectrum without preserving the point spectrum. Positive weights with positive limits are bounded away from zero, so they give an invertible bilateral shift.
- Multiplying $T$ by the inverse translation recovers the diagonal operator, so the compactness condition concerns both tails even though $T$ only steps to the right.
- Zero is not an eigenvalue when every weight is nonzero. On the boundary circles of the annulus, decide each $\lambda$ with the square-summability test itself.
- In the compact example, at $\lambda\ne0$ the recurrence eventually at least doubles the modulus of a nonzero coordinate at each step to the left. The spectrum $\{0\}$ is also the approximate point spectrum: the unit vectors $e_{2n}$ have images of norm $|a|^{2n}\to0$, and approximate eigenvalues always lie in the spectrum.

## Depends on

- [Bilateral translation on square-summable integer sequences](bilateral-shift-clm.md)
- [Diagonal multiplication on a square-summable family](../../integral-and-multiplication/diagonal-operators/diagonal-clm.md)
- [Eigenvalues of a linear map](../../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/eigenvalues.md)
- [Approximate eigenvalues defined by unit vectors](../../spectral-theory/approximate-point-spectrum/is-approximate-eigenvalue.md)

## Proof depends on

- [Inverse translation](bilateral-backward-clm.md)
- [Compactness of a diagonal operator is decay outside finite sets](../../integral-and-multiplication/diagonal-operators/is-compact-operator-diagonal-clm-iff.md)
- [Spectral radius from the norms of powers](../../../operator-algebras/spectral-radius-formula.md)
- [Fredholm alternative for compact operators and nonzero scalars](../../compact-and-fredholm/riesz-schauder-theory/fredholm-alternative.md)
- [Zero in the spectrum of an infinite-dimensional compact operator](../../compact-and-fredholm/spectrum-of-compact-operators/zero-mem-spectrum-of-is-compact-operator.md)
- [Approximate eigenvalues belong to the spectrum without a normality assumption](../../spectral-theory/approximate-point-spectrum/mem-spectrum-of-is-approximate-eigenvalu.md)

## Sources

- Emma D’Aniello and Martina Maiuriello, [“On the spectrum of weighted shifts”](https://doi.org/10.1007/s13398-022-01328-z), *Revista de la Real Academia de Ciencias Exactas, Físicas y Naturales. Serie A. Matemáticas* **117** (2023), article 4. §2.2, Remark 2.8 (p. 4) and Propositions 2.11–2.12 (pp. 5–6) (power norms, annular spectrum and compactness); §3.2, Propositions 3.5–3.6 (pp. 12–15) and the coordinate calculation in the proof of Proposition 3.5 (p. 12) (positive weights with limits at the two ends).
- Frédéric Paulin, [*Compléments de théorie spectrale et d’analyse harmonique*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_magistere2.pdf), Magistère de mathématiques, Université Paris-Sud / master Jacques Hadamard, Université Paris-Saclay, 2018–2019. E.35, p. 140, and its worked solution, pp. 167–168 (the compact example); Proposition 1.36(4–5), pp. 39–41, and Proposition 1.38(vii), pp. 45, 47 (compact spectrum and approximate eigenvalues).
