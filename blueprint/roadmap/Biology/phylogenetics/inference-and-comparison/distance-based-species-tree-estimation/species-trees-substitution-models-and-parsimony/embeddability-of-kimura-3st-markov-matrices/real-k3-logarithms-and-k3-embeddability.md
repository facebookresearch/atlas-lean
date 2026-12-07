# Real K3 logarithms and K3-embeddability

This page asks when a Kimura 3ST (K3) Markov matrix has a real logarithm that keeps the K3 form, which logarithm that is, and when such a logarithm is a rate matrix, all in terms of the eigenvalues of the matrix.

**Setting.** A $4\times4$ *Kimura 3ST* (K3) matrix has the form

$$K(a,b,c,d)=\begin{pmatrix}a&b&c&d\\ b&a&d&c\\ c&d&a&b\\ d&c&b&a\end{pmatrix},$$

and is Markov when $a,b,c,d\ge0$ and $a+b+c+d=1$. Every K3 matrix is diagonalized by the fixed Hadamard matrix $S$ with rows $(1,1,1,1)$, $(1,1,-1,-1)$, $(1,-1,1,-1)$, $(1,-1,-1,1)$: $K(a,b,c,d)=S\,\mathrm{diag}(a+b+c+d,x,y,z)\,S^{-1}$ with $x=a+b-c-d$, $y=a-b+c-d$, $z=a-b-c+d$. For a K3 Markov matrix the first eigenvalue is $a+b+c+d=1$, so K3 Markov matrices have eigenvalues $1,x,y,z$. A matrix $Q$ is a *logarithm* of $M$ if $e^Q=M$, where $e^Q=\sum_{n\ge0}Q^n/n!$. For a real number $t>0$, $\log t$ is its principal (natural) logarithm. For a matrix $M$ with no negative eigenvalues, the *principal logarithm* $\operatorname{Log}M$ is the unique logarithm of $M$ whose eigenvalues are the principal logarithms of the eigenvalues of $M$. A *rate matrix* has nonnegative off-diagonal entries and zero row sums. A Markov matrix $M$ is *embeddable* if $M=e^Q$ for some rate matrix $Q$, and *K3-embeddable* if such a $Q$ can be taken of K3 form.

**Theorem.** Let $M$ be a K3 Markov matrix with eigenvalues $1,x,y,z$. Then $M$ has a real logarithm of K3 form iff $x,y,z>0$, and then it is the principal logarithm $\operatorname{Log}M=S\,\mathrm{diag}(0,\log x,\log y,\log z)\,S^{-1}$. Moreover, $M$ is K3-embeddable iff $x,y,z>0$ and $x\ge yz$, $y\ge xz$, $z\ge xy$.

## Expansion

If $Q$ is a logarithm of $M$, eigenvectors of $Q$ are eigenvectors of $M$ with eigenvalues exponentiated. Writing $\operatorname{Log}M=K(\alpha,\beta,\gamma,\delta)$, the off-diagonal entries are $\tfrac14(\log x-\log y-\log z)$-type combinations, e.g. $\beta=\tfrac14\log(x/(yz))$, so nonnegativity of the rates is exactly $x\ge yz$, $y\ge xz$, $z\ge xy$.

## Sources

- Jordi Roca-Lacostena, Jesús Fernández-Sánchez, "Embeddability of Kimura 3ST Markov matrices", Journal of Theoretical Biology 445 (2018), 128–135, <https://doi.org/10.1016/j.jtbi.2018.02.005>. Published version of arXiv:1703.02263, cited next; locators there refer to the arXiv version.
- J. Roca-Lacostena, J. Fernández-Sánchez, "Embeddability of Kimura 3ST Markov matrices", arXiv:1703.02263 (2017), Theorem 3.3. <https://doi.org/10.48550/arXiv.1703.02263>
