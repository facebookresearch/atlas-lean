# Generic K3-embeddability and identifiability

This page asks how typical two properties are among embeddable matrices of the Kimura 3ST model and of its submodels Kimura 2ST and Jukes–Cantor: having a Markov generator of the model's own form, and having only one generator, so that the substitution rates are identifiable.

**Setting.** A $4\times4$ *Kimura 3ST* (K3) matrix has the form

$$K(a,b,c,d)=\begin{pmatrix}a&b&c&d\\ b&a&d&c\\ c&d&a&b\\ d&c&b&a\end{pmatrix},$$

and is Markov when $a,b,c,d\ge0$ and $a+b+c+d=1$. Every K3 matrix is diagonalized by the fixed Hadamard matrix $S$ with rows $(1,1,1,1)$, $(1,1,-1,-1)$, $(1,-1,1,-1)$, $(1,-1,-1,1)$: $K(a,b,c,d)=S\,\mathrm{diag}(a+b+c+d,x,y,z)\,S^{-1}$ with $x=a+b-c-d$, $y=a-b+c-d$, $z=a-b-c+d$. For a K3 Markov matrix the first eigenvalue is $a+b+c+d=1$, so K3 Markov matrices have eigenvalues $1,x,y,z$. The matrix is *Kimura 2ST* (K2) when $c=d$, equivalently $y=z$, and *Jukes–Cantor* (JC) when $b=c=d$, equivalently $x=y=z$. A matrix $Q$ is a *logarithm* of $M$ if $e^Q=M$, where $e^Q=\sum_{n\ge0}Q^n/n!$. A *rate matrix* (Markov generator) has nonnegative off-diagonal entries and zero row sums, and its off-diagonal entries are the substitution rates. A Markov matrix $M$ is *embeddable* if $M=e^Q$ for some rate matrix $Q$. For a model among K3, K2 and JC, a matrix of that model is *K3-*, *K2-* or *JC-embeddable* if such a $Q$ can be taken of the same form. The rates of an embeddable matrix are *identifiable* when it has only one Markov generator. A property holds for *almost every* embeddable matrix of a model (is *generic* among them) when it fails only on a set of measure zero. Below, $\lambda,\mu\ge0$ are real numbers, and Example 3.6 is the K2 Markov matrix with eigenvalues $1$, $e^{-7}$ and the repeated eigenvalue $-e^{-4}$, that is $\lambda=7$ and $\mu=4$.

**Theorem.** For the Kimura 3ST model, K3-embeddability and identifiability of rates hold for almost every embeddable matrix. For the Kimura 2ST model ($c=d$) neither property is generic among embeddable matrices: for example, K2 matrices with eigenvalues $1$, $e^{-\lambda}$ and a repeated negative eigenvalue $-e^{-\mu}$ with $2\pi\le\lambda\le2\mu$ (Example 3.6 is one) are embeddable with at least two Markov generators but are not K2-embeddable. For Jukes–Cantor ($b=c=d$) every embeddable matrix is JC-embeddable but rate identifiability is not generic: matrices with the repeated positive eigenvalue $e^{-\lambda}$, $\lambda\ge4\pi$, have several Markov generators.

## Expansion

Repeated eigenvalues form a measure-zero set in the 3ST tetrahedron but are forced by the 2ST and JC constraints, where non-principal complex branches $\log\lambda+2\pi ik$ can produce additional real Markov generators.

## Sources

- Jordi Roca-Lacostena, Jesús Fernández-Sánchez, "Embeddability of Kimura 3ST Markov matrices", Journal of Theoretical Biology 445 (2018), 128–135, <https://doi.org/10.1016/j.jtbi.2018.02.005>. Published version of arXiv:1703.02263, cited next; locators there refer to the arXiv version.
- J. Roca-Lacostena, J. Fernández-Sánchez, "Embeddability of Kimura 3ST Markov matrices", arXiv:1703.02263 (2017), Example 3.6 and Theorem 3.9. <https://doi.org/10.48550/arXiv.1703.02263>
