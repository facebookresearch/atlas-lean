# Rayleigh quotient error and the spectral gap

Let $I$ be a finite set, $A \in \mathbb{C}^{I \times I}$ a Hermitian matrix and
$\tilde u \in \mathbb{C}^I$ a unit vector in the Euclidean norm. Write $\tilde\lambda = \tilde u^* A \tilde u$
for its Rayleigh quotient and $r = A\tilde u - \tilde\lambda \tilde u$ for its residual.

Choose any eigenvalue $\lambda$ of $A$ closest to $\tilde\lambda$, allowing ties. Suppose that $A$ has
an eigenvalue different from $\lambda$, and set

$$\delta = \min\{|\mu - \tilde\lambda| : \mu \text{ is an eigenvalue of } A,\ \mu \ne \lambda\}.$$

Then

$$|\tilde\lambda - \lambda| \le \frac{\|r\|_2^2}{\delta}.$$

## Sources

- Y. Saad, *Numerical Methods for Large Eigenvalue Problems*, revised edition, SIAM, 2011, Section 3.2.2, Lemma 3.2, Theorem 3.8 and Corollary 3.4 (not read; unverified). <https://www-users.cse.umn.edu/~saad/eig_book_2ndEd.pdf>
