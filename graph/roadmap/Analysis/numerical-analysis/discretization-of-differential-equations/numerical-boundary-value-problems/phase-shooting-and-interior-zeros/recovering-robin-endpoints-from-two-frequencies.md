# Recovering the two Robin endpoint coefficients from frequencies

Fix a known length $L>0$. Let $\alpha,\beta\in\mathbb R$ be finite, and consider the classical eigenvalue problem $-X''=\lambda X$ on $(0,L)$ with $X'(0)=\alpha X(0)$ and $X'(L)=-\beta X(L)$. A positive frequency is $k>0$ with eigenvalue $k^2$.

If $\alpha+\beta\ne0$, **any two distinct positive frequencies** $k_1,k_2$ determine the unordered pair $\{\alpha,\beta\}$. Put $d_i=k_i\cot(k_i L)$. The denominators below are nonzero and the reconstruction is

$$
 S=\frac{k_2^2-k_1^2}{d_2-d_1},\qquad P=k_1^2-Sd_1,\qquad \{\alpha,\beta\}=\{(S+\sqrt{S^2-4P})/2,(S-\sqrt{S^2-4P})/2\}.
$$

A positive frequency on the grid $k=m\pi/L$, $m\ge1$, instead certifies $\alpha+\beta=0$. In that case the entire positive frequency set is exactly that grid, independent of the endpoint coefficients. There is just one nonpositive eigenvalue, $-\alpha^2$, which recovers the unordered pair even in this exceptional case. Interchanging the two ends cannot be distinguished by any eigenvalues alone.

## Depends on

- [Continuous derivatives up to the boundary](../../../../potential-theory/green-s-identities-and-green-s-functions/differentiability-up-to-the-boundary.md): use the two endpoint traces of a nonzero real $C^2([0,L])$ eigenfunction. Both derivative traces are taken in the direction of increasing $x$.
- [Left-normalized Prüfer shooting phase](left-normalized-shooting-phase.md): the left initial state is determined up to a nonzero scalar. Here use the left normalization $(X(0),X^\prime(0))=(1,\alpha)$, on the same line as the angle-normalized state.

## Proof depends on

- [Global existence and uniqueness for homogeneous linear ODEs](../../../../ordinary-differential-equations/linear-systems-and-fundamental-matrices/exists-unique-has-deriv-at-eq-continuous.md): if $X(0)=0$, the Robin law gives $X^\prime(0)=0$ and uniqueness forces $X=0$. With the indicated normalization the positive-frequency solution is $X=\cos(kx)+(\alpha/k)\sin(kx)$. Its cosine phase is $kx-\arctan(\alpha/k)$. The right law matches the terminal phase to $\arctan(\beta/k)$ modulo $\pi$. Equivalently, without dividing by a cosine, the shooting residual vanishes when $(\alpha\beta-k^2)\sin(kL)+(\alpha+\beta)k\cos(kL)=0$. Thus a grid frequency forces a zero sum. Otherwise $\sin(kL)\ne0$ at every root and $k^2=P+S k\cot(kL)$ with $S=\alpha+\beta$, $P=\alpha\beta$. Two distinct positive roots cannot have equal $d_i$, and subtraction gives the formulas. This remains valid when $\cos(k_iL)=0$. For nonzero $S$ the residual has opposite signs at consecutive positive grid points, so there are always at least two frequencies to use.
- [Terminal phase at the ordered shooting eigenvalues](terminal-phase-at-ordered-eigenvalues.md): the right trace of the left solution tests every eigenvalue. For $S=0$ put $\beta=-\alpha$ in the undivided residual: $-(\alpha^2+k^2)\sin(kL)$ gives all the positive roots. At $\lambda=-\kappa^2<0$, the normalized hyperbolic solution has right residual $(\kappa^2-\alpha^2)\sinh(\kappa L)/\kappa$. Thus only $\kappa=|\alpha|>0$ is possible when $\alpha\ne0$; the eigenfunction is $e^{\alpha x}$. At zero the affine solution $1+\alpha x$ has residual $-\alpha^2 L$, so the zero eigenvalue occurs exactly for $\alpha=\beta=0$. Finally reflection $x\mapsto L-x$ exchanges the two boundary coefficients while preserving the equation.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=145), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §4.2.2, Examples 4.2.6–4.2.7, (4.2.27)–(4.2.33), printed pp. 135–136. Ivrii derives the forward trigonometric and hyperbolic shooting equations. The two-frequency reconstruction, its exceptional positive spectrum and the recovery using a nonpositive level are deductions; the undivided residual avoids spurious exclusions at tangent poles.
