# Compactness of the regular Sturm–Liouville resolvent

Let $L$ be the regular separated Sturm–Liouville operator on $H_0=C([a,b],\mathbb C)$ with its weighted inner product. At each $z\in\mathbb C$ that is not an eigenvalue, $R_z=(L-zI)^{-1}$ is compact as an operator on $H_0$: for every norm-bounded sequence $(g_j)$ in $H_0$, some subsequence of $(R_zg_j)$ converges in $H_0$ for the norm $\|\cdot\|_r$.

If $z$ is real and is not an eigenvalue, the resolvent is also symmetric:

$$
\langle f,R_zg\rangle_r=\langle R_z f,g\rangle_r\qquad(f,g\in H_0).
$$

## Depends on

- [Regular Sturm–Liouville operator with separated boundary conditions](separated-boundary-operator.md)
- [Green kernel of the regular Sturm–Liouville resolvent](green-kernel-resolvent.md)

## Proof depends on

- [Eigenvalues as zeros of the boundary Wronskian](zeros-of-the-boundary-wronskian.md)
- [Cauchy–Schwarz inequality in an inner product space](../../../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md)
- [Arzelà–Ascoli in C([0,1])](../../../../../Probability/convergence-of-measures/tightness-in-c-0-1-from-a-modulus-of-continuity/is-compact-closure-of-bounded-equicontin.md) — the interval compactness criterion, applied to the real and imaginary parts
- [Fubini's theorem for iterated integrals](../../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md)

## Expansion

- Prove that $G_z(x,t)^*=G_{z^*}(x,t)$ for $x,t\in[a,b]$ whenever $W(z)\ne0$ (stated without proof in Teschl, 2012, §5.4, (5.63)–(5.66), p. 158).
- Prove that $G_z(x,t)=G_z(t,x)$ for $x,t\in[a,b]$ whenever $W(z)\ne0$ (stated without proof in Teschl, 2012, §5.4, (5.66), p. 158).

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf), AMS, Graduate Studies in Mathematics 140, author-hosted version, §5.2, (5.36) and the compactness definition following (5.40), pp. 149–150; §5.4, Lemma 5.10, pp. 159–160.

## Related topics

- [Integral operators with continuous kernels are compact](../../../../operator-theory/integral-and-multiplication/integral-operators-with-continuous-kernels/is-compact-operator-kernel-operator.md)
