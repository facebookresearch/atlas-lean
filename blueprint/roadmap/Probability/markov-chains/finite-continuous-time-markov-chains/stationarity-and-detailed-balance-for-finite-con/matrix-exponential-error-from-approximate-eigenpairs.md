# Matrix exponential error from approximate eigenpairs

Let $S$ be a real symmetric negative semidefinite $n\times n$ matrix, with $n\ge1$, let $V$ be an invertible real $n\times n$ matrix, and let $\Lambda$ be a real diagonal $n\times n$ matrix. Use the Euclidean operator norm $\|\cdot\|_2$ and put

$$R=SV-V\Lambda,\qquad E=V^{\mathsf T}V-I,\qquad \kappa=\|V\|_2\|V^{-1}\|_2,\qquad \lambda_+=\max(0,\max_i\Lambda_{ii}).$$

For $t\ge0$, define $X_A(t)=Ve^{t\Lambda}V^{-1}$ and $X_B(t)=Ve^{t\Lambda}V^{\mathsf T}$. Then

$$\begin{aligned}
\|e^{tS}-X_A(t)\|_2&\le t\|R\|_2\|V^{-1}\|_2\kappa e^{t\lambda_+},\\
\|e^{tS}-X_B(t)\|_2&\le (t\|R\|_2\|V^{-1}\|_2+\|E\|_2)\kappa e^{t\lambda_+}.
\end{aligned}$$

Here $X_A(0)=I$, $X_B(0)=VV^{\mathsf T}$, and $\|I-VV^{\mathsf T}\|_2=\|E\|_2$. The functions $X_B(t)$ and $e^{tV\Lambda V^{\mathsf T}}$ agree for all $t\ge0$ exactly when $V$ is orthogonal; no inequality at an individual positive time is asserted.

If $\|E\|_2<1$, then

$$\|V\|_2\le\sqrt{1+\|E\|_2},\qquad \|V^{-1}\|_2\le(1-\|E\|_2)^{-1/2},\qquad \kappa\le\sqrt{\frac{1+\|E\|_2}{1-\|E\|_2}}.$$

Also $\lambda_{\max}(V\Lambda V^{\mathsf T})\le \lambda_+\|V\|_2^2$, hence it is at most $\lambda_+(1+\|E\|_2)$ when $\|E\|_2<1$. This last estimate concerns the generator of $e^{tV\Lambda V^{\mathsf T}}$, not the definition of $X_B$.

## Expansion

Statement prerequisites:

- [Largest eigenvalue](../../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-spectral-norm-of-hermitian-matri/largest-and-smallest-eigenvalues/lambda-max.md)

Proof prerequisites:

- [Submultiplicativity of the operator norm](../../../../Analysis/operator-theory/bounded-operators/operator-norm-submultiplicative.md), for the matrix-product estimates.
- [Real singular value decomposition](../../../../LinearAlgebra/matrix-decompositions/singular-value-decomposition/singular-value-decomposition-theorem/real-singular-value-decomposition.md), for the two Gram matrices and the extremal singular values.

## Proof

Let $B=V\Lambda V^{-1}$. The power series gives $e^{uB}=Ve^{u\Lambda}V^{-1}$ and $S-B=RV^{-1}$. Thus $\|e^{uB}\|_2\le\kappa e^{u\lambda_+}$ for $u\ge0$. The other exponential is a contraction: the derivative of $\|e^{uS}x\|_2^2$ is $2(e^{uS}x)^{\mathsf T}S(e^{uS}x)\le0$.

Differentiate $e^{sS}e^{(t-s)B}$ in $s$ and integrate from $0$ to $t$. The endpoint difference is $e^{tS}-e^{tB}$, and the integrand is $e^{sS}(S-B)e^{(t-s)B}$. Taking norms and using both semigroup bounds gives the estimate for $X_A$. Next, $V^{\mathsf T}=(I+E)V^{-1}$, so

$$X_B(t)-X_A(t)=Ve^{t\Lambda}EV^{-1}.$$

Its norm is at most $\kappa e^{t\lambda_+}\|E\|_2$. Adding this to the first bound proves the estimate for $X_B$.

Writing $V=U\Sigma W^{\mathsf T}$ by the real singular value decomposition gives $V^{\mathsf T}V=W\Sigma^2W^{\mathsf T}$ and $VV^{\mathsf T}=U\Sigma^2U^{\mathsf T}$. This proves the equality of the two Gram defects. All squared singular values lie in $[1-\|E\|_2,1+\|E\|_2]$, giving the bounds on $V$, its inverse, and their product. For any unit vector $x$,

$$x^{\mathsf T}V\Lambda V^{\mathsf T}x\le\lambda_+\|V^{\mathsf T}x\|_2^2\le\lambda_+\|V\|_2^2.$$

Taking a unit eigenvector for the largest eigenvalue proves the stated generator estimate. Finally, equality of the congruence expressions at $t=0$ forces $VV^{\mathsf T}=I$; in that case the power series gives equality at every time. Exact orthonormal eigenpairs of $S$ have $R=E=0$, so both error bounds vanish.

## Sources

- C. Moler and C. Van Loan, *Nineteen Dubious Ways to Compute the Exponential of a Matrix, Twenty-Five Years Later*, SIAM Review 45 (2003), 3–49, Section 2 and Method 14 (sensitivity, similarity and eigenvector conditioning). The residual and Gram-defect estimates are derived above.
- G. H. Golub and C. F. Van Loan, *Matrix Computations*, 4th ed., Johns Hopkins University Press (2013), Theorem 2.4.1 (singular value decomposition).
