# The inverse Gauss branch for a digit word

Let $I=[0,1]$, let $U=I\setminus\mathbb Q$, and set $G(0)=0$ and $G(x)=1/x-\lfloor 1/x\rfloor$ for $0<x\le1$. For each positive integer $k$, the restriction of $G$ to $J_k=(1/(k+1),1/k]$ is a bijection onto $[0,1)$ with inverse $b_k(y)=1/(k+y)$. Use the same formula to extend $b_k$ to $I$; at the added endpoint, $G(b_k(1))=0$, not $1$.

For an integer $n\ge1$ and a word $w=(k_1,\ldots,k_n)$ of positive integers, let $D_w=\{x\in I:G^{j-1}(x)\in J_{k_j}\text{ for }1\le j\le n\}$, where $G^0$ is the identity and $G^j$ is the $j$-fold iterate. Write the digit-ordered product of the matrices $\begin{pmatrix}0&1\\1&k_j\end{pmatrix}$, from $j=1$ on the left to $j=n$ on the right, as $\begin{pmatrix}p'&p\\q'&q\end{pmatrix}$. The extended inverse branch on $I$ is

$$
b_w(y)=(b_{k_1}\circ\cdots\circ b_{k_n})(y)=\frac{p+p'y}{q+q'y}.
$$

Its restriction to $(0,1)$ is the inverse of the bijection given by $G^n$ from the interior of $D_w$ in $\mathbb R$ onto $(0,1)$. Its restriction to $U$ is the inverse of the bijection $G^n:C_w\to U$, where $C_w=D_w\cap U$ is the irrational cylinder.

## Depends on

- [Convergent matrix](../../../NumberTheory/continued-fractions-expansions/part-01/gauss-kuzmin-masses-of-continued-fraction-string/convergent-matrix.md)

## Proof depends on

None.

## Sources

- Yves Benoist and Frédéric Paulin, Systèmes dynamiques élémentaires, École normale supérieure course notes (2000–2003 courses), §6.3.1 and proof of Lemma 6.4, pp. 48–49, https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_sysdyn.pdf (PDF SHA-256 prefix edd667791e6dd12d).
- Frédéric Paulin, Introduction à la théorie ergodique et aux systèmes dynamiques topologiques et différentiables, Université Paris-Saclay course notes (2026–27 preliminary version, 27 November 2026 build), §6.2.1, equation (70) and the inverse formula in the proof of Lemma 6.6, pp. 152–154, https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_TheoErgSysDynM2.pdf.
