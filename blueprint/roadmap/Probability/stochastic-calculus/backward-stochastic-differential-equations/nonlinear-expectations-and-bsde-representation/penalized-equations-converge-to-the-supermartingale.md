# Penalized equations converge to the supermartingale

In the setting of [uniform bounds for penalized equations](uniform-bounds-for-penalized-equations.md): $(Y_t)$ is a continuous $\mathcal{E}$-supermartingale with $E[\sup_{t \le T} |Y_t|^2] < \infty$, the penalized solutions $y^{(n)}$ increase in $n$ and lie below $Y$, $A^{(n)}(t) = n \int_0^t (Y_s - y^{(n)}(s)) \, ds$, and the pairs $(g^{(n)}, z^{(n)})$ satisfy $|g^{(n)}| \le \mu |z^{(n)}|$, $|g^{(n)} - g^{(m)}| \le \mu |z^{(n)} - z^{(m)}|$ and

$$
y^{(n)}(t) = Y_T + \int_t^T g^{(n)}(s) \, ds + A^{(n)}_T - A^{(n)}_t - \int_t^T z^{(n)}(s) \, dB_s .
$$

**Theorem.** $y^{(n)}(t) \uparrow Y_t$ for almost every $t$, almost surely. There are progressive processes $g, z$ with $E \int_0^T (g(s)^2 + z(s)^2) \, ds < \infty$ and an increasing process $A$ with $A_0 = 0$ such that

$$
Y_t = Y_T + \int_t^T g(s) \, ds + A_T - A_t - \int_t^T z(s) \, dB_s , \qquad 0 \le t \le T ,
$$

and $z^{(n)} \to z$ and $g^{(n)} \to g$ strongly in $L^2(\Omega \times [0, T])$, and $A^{(n)}(t) \to A(t)$ strongly in $L^2(\Omega, \mathcal{F}_T, P)$ for every $t$.

*Proof of the first claim.* The bound on $E[(A^{(n)}_T)^2]$, uniform in $n$, gives $E[(\int_0^T (Y_s - y^{(n)}(s)) \, ds)^2] \le C / n^2$, so $\int_0^T (Y_s - y^{(n)}(s)) \, ds \to 0$ almost surely along the monotone sequence; as $y^{(n)}$ increases and stays below $Y$, $y^{(n)}(t) \uparrow Y_t$ for almost every $t$, almost surely.

## Depends on

- [Uniform bounds for penalized equations](uniform-bounds-for-penalized-equations.md): the penalized solutions, their representing pairs and their bounds.

## Proof depends on

- [Uniform bounds for penalized equations](uniform-bounds-for-penalized-equations.md): the bound on $E[(A^{(n)}_T)^2]$, for the first claim.

## Sources

- F. Coquet, Y. Hu, J. Mémin and S. Peng, “Filtration-consistent nonlinear expectations and related g-expectations”, *Probability Theory and Related Fields* 123 (2002), 1–27, <https://doi.org/10.1007/s004400100172>; publisher-hosted version of record (Springer): Section 6, the end of the proof of Theorem 6.3, after Lemma 6.3 (pp. 22–23: “(6.10)–(ii) obviously implies that $y^{(n)}(\cdot) \nearrow Y(\cdot)$”, the form of $Y$ from Theorem 2.1 of Peng (1999), and the strong $L^2$ convergence of $z^{(n)}$, $g^{(n)}$ and $A^{(n)}(t)$), which applies Theorem 2.1 of S. Peng (1999), “Monotonic limit theorem of BSDE and nonlinear decomposition theorem of Doob–Meyer's type”, *Probability Theory and Related Fields* 113, 473–499.
