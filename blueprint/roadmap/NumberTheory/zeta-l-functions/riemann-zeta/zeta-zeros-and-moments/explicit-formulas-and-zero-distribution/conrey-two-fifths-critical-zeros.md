# Conrey's theorem that more than two fifths of zeta zeros lie on the critical line

Conrey proved unconditionally that more than two fifths of the nontrivial zeros of the Riemann zeta function lie on the critical line $\operatorname{Re}(s) = \tfrac{1}{2}$, and more than $40.1\%$ are simple critical-line zeros.

For the Riemann zeta function,

$$
\liminf_{T \to \infty} \frac{N_0(T)}{N(T)} > \frac{2}{5}
\qquad \text{and} \qquad
\liminf_{T \to \infty} \frac{N_0^*(T)}{N(T)} > \frac{2}{5}.
$$

Specifically, Conrey (1989, Theorem 1) established the numerical lower bounds $\liminf_{T \to \infty} N_0(T)/N(T) \ge 0.4077$ and $\liminf_{T \to \infty} N_0^*(T)/N(T) \ge 0.401$ by extending the permissible length of the Levinson mollifier from $T^{1/2 - \varepsilon}$ to $T^{4/7 - \varepsilon}$.

## Depends on

- [Zero-counting function of the Riemann zeta function](../../zeros-of-the-riemann-zeta-function/zeta-zero-count.md)
- [Critical-line zero-counting functions $N_0(T)$ and $N_0^*(T)$](critical-line-zero-count.md)

## Proof depends on

- [Zero-counting function of the Riemann zeta function](../../zeros-of-the-riemann-zeta-function/zeta-zero-count.md)
- [Critical-line zero-counting functions $N_0(T)$ and $N_0^*(T)$](critical-line-zero-count.md)
- [Levinson's theorem that at least one third of zeta zeros lie on the critical line](levinson-one-third-critical-zeros.md)

## Expansion

Break the proof into: (1) formulating the generalized Levinson–Conrey auxiliary differential operator $V(s) = Q\bigl(-\frac{1}{L}\frac{d}{ds}\bigr)\zeta(s)$ for a real polynomial $Q$ with $Q(0) = 1$ and $Q(x) + Q(1 - x) = 1$; (2) estimating the twisted second moment $\int_T^{2T} |\psi V(\tfrac{1}{2} - R/L + it)|^2\,dt$ for a mollifier $\psi$ of length $y = T^\theta$ with $\theta < \tfrac{4}{7}$ by reducing the off-diagonal terms to averages of Kloosterman sums; (3) invoking the Deshouillers–Iwaniec spectral bounds for sums of Kloosterman sums to control the error terms for all $\theta < \tfrac{4}{7}$; and (4) optimizing the polynomials $P$ and $Q$ and shift parameter $R$ to establish the lower bounds $> 0.4077$ for $N_0(T)/N(T)$ and $> 0.401$ for $N_0^*(T)/N(T)$.

## Sources

- J. B. Conrey, *More than two fifths of the zeros of the Riemann zeta function are on the critical line*, [J. Reine Angew. Math. 399 (1989), 1–26](https://doi.org/10.1515/crll.1989.399.1), Theorem 1, p. 4.
- J.-M. Deshouillers and H. Iwaniec, *Kloosterman sums and Fourier coefficients of cusp forms*, [Invent. Math. 70 (1982), 219–288](https://doi.org/10.1007/BF01390728).
