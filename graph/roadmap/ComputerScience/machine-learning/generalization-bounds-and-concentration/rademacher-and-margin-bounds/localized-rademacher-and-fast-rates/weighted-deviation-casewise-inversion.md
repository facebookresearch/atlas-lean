# Casewise inversion of a one-sided weighted deviation

Let $P$ be a probability measure on a measurable space $\mathcal X$, let $n\ge1$ be an integer, and fix points $x_1,\ldots,x_n\in\mathcal X$. Write $Pf=\int f\,dP$ and $P_nf=n^{-1}\sum_{i=1}^n f(x_i)$. Let $\mathcal F$ be a nonempty class of bounded measurable real-valued functions, and suppose $T:\mathcal F\to[0,\infty)$ obeys $T(f)\le BPf$ for all $f\in\mathcal F$ and some $B>0$. Fix $r>0$ and $K>1$. Choose one weight and factor for the whole class: either $w(f)=\max\{r,T(f)\}$ with $\eta=1$, or $w(f)=\min\{r\lambda^k:k\in\{0,1,2,\ldots\},\ r\lambda^k\ge T(f)\}$ with $\eta=\lambda$ for a fixed $\lambda>1$. If

$$
\sup_{f\in\mathcal F}\frac{r}{w(f)}(Pf-P_nf)\le \frac{r}{\eta BK},
$$

then every $f\in\mathcal F$ satisfies

$$
Pf\le
\begin{cases}
P_nf+\dfrac{r}{\eta BK},& T(f)\le r,\\
\dfrac{K}{K-1}P_nf,& T(f)>r.
\end{cases}
$$

## Depends on

- [Bernstein class condition for fast excess-risk rates](bernstein-class-condition.md)

## Proof depends on

None.

## Sources

- P. L. Bartlett, O. Bousquet, and S. Mendelson, "Local Rademacher complexities", The Annals of Statistics 33(4) (2005), 1497–1537, doi:10.1214/009053605000000282, Section 3.2, proof of Lemma 3.8, cases T(f) ≤ r and T(f) > r and the analogous maximum-weight case.
