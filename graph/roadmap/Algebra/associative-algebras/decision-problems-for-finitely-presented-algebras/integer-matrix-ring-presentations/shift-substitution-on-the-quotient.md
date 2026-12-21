# Substitution by the two shifts descends to the quotient

Fix an integer $n\ge 2$. Let $F=\mathbb Z\langle x,y\rangle$ be the ring of finite integer linear combinations of words in two distinct letters $x,y$, with multiplication given by concatenation and the empty word as identity. Let $J$ be the smallest two-sided ideal of $F$ containing $x^n$, $y^n$, and $xy+y^{n-1}x^{n-1}-1$. Write $R_n=F/J$ and $[f]=f+J$ for the class of $f\in F$. In the ring $M_n(\mathbb Z)$ of $n\times n$ integer matrices, index rows and columns by $0,\ldots,n-1$ and let $E_{ij}$ have entry $1$ at $(i,j)$ and $0$ elsewhere. Set

$$
X=\sum_{i=0}^{n-2}E_{i,i+1},\qquad Y=\sum_{i=0}^{n-2}E_{i+1,i}.
$$

The rule $\Phi([f])=f(X,Y)$ is well-defined and gives a ring homomorphism from $R_n$ to $M_n(\mathbb Z)$ that preserves the identity. Here $f(X,Y)$ evaluates each word as the ordered product of its substituted letters, evaluates the empty word as the identity matrix, and extends by integer linearity.

## Depends on

None.

## Proof depends on

None.

## Sources

- Martin Kassabov, "Presentations of matrix rings", Groups, Complexity, Cryptology 2 (2010), 51–57, doi:10.1515/GCC.2010.003; arXiv:0907.3701v1, opening of the proof of Theorem 1, p. 1.
