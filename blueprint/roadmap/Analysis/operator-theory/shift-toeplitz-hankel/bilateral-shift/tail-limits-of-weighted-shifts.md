# What the two tails of a weighted shift determine

On $\ell^2(\mathbb Z,\mathbb C)$ let $T e_j=w_j e_{j+1}$ for a bounded sequence of complex weights. Compactness asks whether the weights vanish at **both** ends of the integer line. Eigenvalues ask a different question: can a single solution of $w_jx_j=\lambda x_{j+1}$ be square-summable at both ends?

Suppose, for instance, that all weights are positive real numbers with distinct positive limits $L$ on the left and $R$ on the right. The full spectrum is the closed annulus between the circles of radii $L$ and $R$. Its interior consists entirely of eigenvalues if $L>R$, but contains no eigenvalue if $L<R$; in the latter case even the boundary circles contain none. Thus interchanging the two limits preserves the full spectrum without preserving the point spectrum.

## Expansion

- For $T=S D_w$, where $S$ translates the basis one step to the right, show that $\|T^m\|=\sup_{j\in\mathbb Z}|w_j\cdots w_{j+m-1}|$ for each integer $m\ge1$.
- Characterise compactness for arbitrary bounded complex weights: $T$ is compact if and only if $w_j\to0$ as $|j|\to\infty$. Multiplying by the inverse translation recovers the diagonal operator, so the condition concerns both tails even though $T$ only steps to the right.
- For strictly positive weights and $\lambda\ne0$, put $P_n=w_0\cdots w_{n-1}$ and $Q_n=w_{-n}\cdots w_{-1}$ for $n\ge1$. The unique candidate eigenvector with $x_0=1$ has $x_n=P_n/\lambda^n$ and $x_{-n}=\lambda^n/Q_n$. Thus $\lambda$ is an eigenvalue exactly when both sequences of coordinates are square-summable; zero is not an eigenvalue.
- If the weights are positive with distinct positive limits $L=\lim_{n\to\infty}w_{-n}$ and $R=\lim_{n\to\infty}w_n$, determine the full spectrum: $\min(L,R)\le |\lambda|\le\max(L,R)$. These hypotheses bound the weights away from zero, so this is an invertible bilateral shift.
- Under the same limit hypotheses determine the point spectrum off the boundary circles. If $L>R$, both tails of the candidate eigenvector decay geometrically for $R<|\lambda|<L$, so every such $\lambda$ is an eigenvalue; use the square-summability test itself on the boundaries. If $L<R$, no $\lambda$ is an eigenvalue.

## A compact example

Take nonzero complex $a,b$ of modulus less than one, with $w_j=a^{|j|}$ on even indices and $w_j=b^{|j|}$ on odd indices. Since $w_0=1$, the norm is one, although both tails vanish. There is no eigenvector at zero since every weight is nonzero; at $\lambda\ne0$ the recurrence eventually at least doubles the modulus of a nonzero coordinate at each step to the left. Compactness then leaves $\{0\}$ as the full spectrum. It is also the approximate point spectrum: the unit vectors $e_{2n}$ have images of norm $|a|^{2n}\to0$, and approximate eigenvalues always lie in the spectrum.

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

- Emma D’Aniello and Martina Maiuriello, [“On the spectrum of weighted shifts”](https://doi.org/10.1007/s13398-022-01328-z), *Revista de la Real Academia de Ciencias Exactas, Físicas y Naturales. Serie A. Matemáticas* **117** (2023), article 4. §2.2, Remark 2.8 and Propositions 2.11–2.12 (power norms, annular spectrum and compactness); §3.2, Propositions 3.5–3.6 and the coordinate calculation in the proof of Proposition 3.5 (positive weights with limits at the two ends).
- Frédéric Paulin, [*Compléments de théorie spectrale et d’analyse harmonique*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_magistere2.pdf), Magistère de mathématiques, Université Paris-Sud / master Jacques Hadamard, Université Paris-Saclay, 2018–2019. E.35, p. 140, and its worked solution, pp. 167–168 (the compact example); Proposition 1.36(4–5), pp. 39–41, and Proposition 1.38(vii), pp. 45, 47 (compact spectrum and approximate eigenvalues).
