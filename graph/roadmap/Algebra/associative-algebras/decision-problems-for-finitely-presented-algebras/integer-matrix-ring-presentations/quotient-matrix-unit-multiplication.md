# Matrix-unit multiplication in the presentation quotient

Fix an integer $n\ge 2$. Let $F=\mathbb Z\langle x,y\rangle$ be the ring of finite integer linear combinations of words in two distinct letters $x,y$, with multiplication given by concatenation and the empty word as identity. Let $J$ be the smallest two-sided ideal of $F$ containing $x^n$, $y^n$, and $xy+y^{n-1}x^{n-1}-1$. In the quotient ring $R_n=F/J$, write $\bar x=x+J$ and $\bar y=y+J$. For integers $0\le i,j<n$ put $a_{ij}=\bar y^i\bar x^j-\bar y^{i+1}\bar x^{j+1}$, with zeroth powers equal to the identity. For integers $0\le i,j,k,\ell<n$, their product is

$$
a_{ij}a_{k\ell}=\begin{cases}a_{i\ell}&\text{if }j=k,\\0&\text{if }j\ne k.\end{cases}
$$

## Depends on

None.

## Proof depends on

- [The quotient generators shift the indices of the monomial differences](generator-action-on-monomial-differences.md)

## Sources

- Martin Kassabov, "Presentations of matrix rings", Groups, Complexity, Cryptology 2 (2010), 51–57, doi:10.1515/GCC.2010.003; arXiv:0907.3701v1, Definition 4, p. 2, and multiplication clause of Lemma 6, p. 3.
