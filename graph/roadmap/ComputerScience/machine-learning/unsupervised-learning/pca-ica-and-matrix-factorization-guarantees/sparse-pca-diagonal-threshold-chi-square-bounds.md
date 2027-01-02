# Chi-square error bounds for sparse PCA diagonal thresholding

**Lemma (Amini–Wainwright, Section 3, equation (18) and the ensuing tail bounds).** Let $n\ge1$ and $1\le k<p$ be integers. Fix $\beta>0$ and a set $S\subseteq\{1,\ldots,p\}$ of size $k$. Let $z^*\in\mathbb R^p$ satisfy $z_j^*\in\{-1/\sqrt{k},1/\sqrt{k}\}$ for every $j\in S$ and $z_j^*=0$ for every $j\notin S$, so that $S$ is its exact support. Take independent observations $X_1,\ldots,X_n$ with law $N(0,I_p+\beta z^*(z^*)^\top)$, where $I_p$ is the identity matrix. For $j\in\{1,\ldots,p\}$, let $X_{ij}$ denote the $j$-th coordinate of $X_i$. Write $D_j=n^{-1}\sum_{i=1}^n X_{ij}^2$ for the sample second moment of coordinate $j$, and let $C$ have the chi-square distribution with $n$ degrees of freedom.

Choose $0<\tau<\beta/k$. Selecting the indices of the $k$ largest $D_j$ recovers $S$ unless at least one of the following two events occurs. Their probabilities satisfy

$$
\begin{aligned}
\Pr\!\left(\max_{j\notin S}D_j\ge 1+\tau\right)
&\le (p-k)\Pr\!\left(C/n\ge 1+\tau\right),\\
\Pr\!\left(\min_{j\in S}D_j<1+\tau\right)
&\le k\Pr\!\left(C/n<\frac{1+\tau}{1+\beta/k}\right).
\end{aligned}
$$

For each coordinate, the observations are independent centered Gaussians with variance $1$ off $S$ and $1+\beta/k$ on $S$. Dividing the sum of their squares by the respective variance gives the chi-square law. A union bound within each group gives the two inequalities without requiring independence between coordinates. If neither event occurs, every second moment on $S$ is strictly larger than every second moment off $S$.

## Sources

- A. A. Amini and M. J. Wainwright, *High-dimensional analysis of semidefinite relaxations for sparse principal components*, Annals of Statistics 37(5B) (2009), §3, equation (18) on p. 2887 and the first two unnumbered probability displays on p. 2888. <https://doi.org/10.1214/08-AOS664>
