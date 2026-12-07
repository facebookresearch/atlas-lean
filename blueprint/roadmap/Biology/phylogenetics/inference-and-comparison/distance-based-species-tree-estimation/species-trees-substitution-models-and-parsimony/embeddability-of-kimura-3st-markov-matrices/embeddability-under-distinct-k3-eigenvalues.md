# Embeddability under distinct K3 eigenvalues

This page considers a Kimura 3ST (K3) Markov matrix whose eigenvalues other than 1 are pairwise distinct. It asks which real logarithms such a matrix has, and when it is embeddable, with or without asking for a generator of K3 form.

**Setting.** A $4\times4$ *Kimura 3ST* (K3) matrix has the form

$$K(a,b,c,d)=\begin{pmatrix}a&b&c&d\\ b&a&d&c\\ c&d&a&b\\ d&c&b&a\end{pmatrix},$$

and is Markov when $a,b,c,d\ge0$ and $a+b+c+d=1$. Every K3 matrix is diagonalized by the fixed Hadamard matrix $S$ with rows $(1,1,1,1)$, $(1,1,-1,-1)$, $(1,-1,1,-1)$, $(1,-1,-1,1)$: $K(a,b,c,d)=S\,\mathrm{diag}(a+b+c+d,x,y,z)\,S^{-1}$ with $x=a+b-c-d$, $y=a-b+c-d$, $z=a-b-c+d$. For a K3 Markov matrix the first eigenvalue is $a+b+c+d=1$, so K3 Markov matrices have eigenvalues $1,x,y,z$. A matrix $Q$ is a *logarithm* of $M$ if $e^Q=M$, where $e^Q=\sum_{n\ge0}Q^n/n!$. For a matrix $M$ with no negative eigenvalues, the *principal logarithm* $\operatorname{Log}M$ is the unique logarithm of $M$ whose eigenvalues are the principal logarithms of the eigenvalues of $M$; for a K3 Markov matrix with $x,y,z>0$ it is $S\,\mathrm{diag}(0,\log x,\log y,\log z)\,S^{-1}$. A *rate matrix* has nonnegative off-diagonal entries and zero row sums. A Markov matrix $M$ is *embeddable* if $M=e^Q$ for some rate matrix $Q$ (a *generator* of $M$, whose off-diagonal entries are the substitution rates), and *K3-embeddable* if such a $Q$ can be taken of K3 form.

**Theorem.** Let $M$ be a K3 Markov matrix with eigenvalues $1,x,y,z$. If $x,y,z$ are pairwise distinct, every real logarithm of $M$ is $\operatorname{Log}M$, so $M$ is embeddable iff it is K3-embeddable iff $x,y,z>0$ and $x\ge yz$, $y\ge xz$, $z\ge xy$, and the generator (the substitution rates) is unique.

## Expansion

If $Q$ is a logarithm of $M$, eigenvectors of $Q$ are eigenvectors of $M$ with eigenvalues exponentiated; with distinct eigenvalues the eigenvectors are the columns of $S$, so any real logarithm is simultaneously diagonalized by $S$, has K3 form, and real eigenvalues force the principal branch.

## Sources

- Jordi Roca-Lacostena, Jesús Fernández-Sánchez, "Embeddability of Kimura 3ST Markov matrices", Journal of Theoretical Biology 445 (2018), 128–135, <https://doi.org/10.1016/j.jtbi.2018.02.005>. Published version of arXiv:1703.02263, cited next; locators there refer to the arXiv version.
- J. Roca-Lacostena, J. Fernández-Sánchez, "Embeddability of Kimura 3ST Markov matrices", arXiv:1703.02263 (2017), Lemma 3.4 and Corollary 3.5. <https://doi.org/10.48550/arXiv.1703.02263>
