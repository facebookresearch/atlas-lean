# Hölder estimate at Sobolev order $n/2+\gamma$

Fix $0<\gamma<1$. Each $u\in H^{n/2+\gamma}(\mathbb R^n)$ has a representative $v$ tending to zero at infinity that is globally Hölder continuous of exponent $\gamma$. There is a constant $C_{n,\gamma}$ independent of $u$ such that, for every $x,y\in\mathbb R^n$,

$$
|v(x)-v(y)|\le C_{n,\gamma}\,\|u\|_{H^{n/2+\gamma}}\,|x-y|^\gamma.
$$

## Depends on

- [The Fourier Sobolev space $H^s(\mathbb R^n)$](sobolev-space-of-real-order.md)
- [Weighted $L^2$ realization of $H^s(\mathbb R^n)$](weighted-fourier-realization.md)
- [The spaces $C_\infty^k(\mathbb R^n)$](derivatives-vanishing-at-infinity.md)
- [Hölder continuity](../../partial-differential-equations/singularity-formation-for-the-euler-equations/holder.md)

## Proof depends on

- [Embedding of $H^s(\mathbb R^n)$ into $C_\infty^k(\mathbb R^n)$](embedding-into-classical-functions-vanishing-at-infinity.md)
- [Classical derivatives from integrable Fourier moments](classical-derivatives-from-integrable-fourier-moments.md)
- [Cauchy–Schwarz inequality in an inner product space](../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md)

## Expansion

Attach the radial integration formula in dimension $n$ and the resulting weighted bound for the Fourier increment $e^{i\xi\cdot y}-1$ (Teschl, (A.62), p. 326, and proof of Lemma 7.15, pp. 196–197).

- Prove that if $g(x) = \tilde g(|x|)$ is a radial integrable (or nonnegative measurable) function on $\mathbb R^n$, then $\int_{\mathbb R^n} \tilde g(|x|)\,d^n x = S_n \int_0^\infty \tilde g(r) r^{n-1}\,dr$, where $S_n = nV_n$ is the surface area of the unit sphere and $V_n$ the volume of the unit ball (Teschl, 2014, Appendix A, Lemma A.33, equations (A.61)–(A.62), p. 326).
- Prove that for $0 < \gamma < 1$, $\langle p \rangle = (1 + |p|^2)^{1/2}$ and every $y \in \mathbb R^n \setminus \{0\}$, $\int_{\mathbb R^n} |e^{ip\cdot y} - 1|^2 \langle p \rangle^{-(n+2\gamma)}\,d^n p \le \frac{(4-3\gamma)S_n}{2\gamma(1-\gamma)} |y|^{2\gamma}$ (stated without proof in Teschl, 2014, §7.2, proof of Lemma 7.15, pp. 196–197).
## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf), 2nd ed., AMS, Graduate Studies in Mathematics 157, §7.2, Lemma 7.15, (7.27) and the weighted integral in its proof, pp. 196–197, with norm from (7.20), p. 194.

## Related topics

- [The homogeneous Sobolev seminorm controls the Hölder seminorm](../sobolev-embedding-theorem/exists-holder-seminorm-le-mul-dot-hsemin.md)
