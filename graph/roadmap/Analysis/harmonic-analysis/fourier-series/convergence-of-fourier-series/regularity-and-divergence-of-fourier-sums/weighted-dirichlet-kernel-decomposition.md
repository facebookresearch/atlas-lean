# Sine and cosine decomposition of the weighted Dirichlet kernel

**Lemma (Kinnunen, §2.10, proof of Theorem 2.49, p. 35).** Let $N$ be a nonnegative integer and $t$ a real number with $0<|t|<\pi$. At such $t$, the Dirichlet kernel is $D_N(t)=\sin((N+\tfrac12)t)/\sin(t/2)$. Then

$$
tD_N(t)=\frac{t\cos(t/2)}{\sin(t/2)}\sin(Nt)+t\cos(Nt).
$$

**Proof.** Apply the sine addition formula to $Nt+t/2$. After multiplying by $t/\sin(t/2)$, the term containing $\cos(Nt)\sin(t/2)$ simplifies to $t\cos(Nt)$.

## Sources

- Juha Kinnunen, *Partial Differential Equations*, Aalto University, 2025, [§2.10, proof of Theorem 2.49, p. 35](https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=38) (decomposition of $tD_N(t)$).

## Related topics

- [Fourier convergence at a point of differentiability](fourier-convergence-at-a-point-of-differentiability.md)
