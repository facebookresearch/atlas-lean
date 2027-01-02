# Mellin half-line norm of the energy-localized free kernel

Let $n\ge 1$ be an integer, $0<a<b$, and $R\in\mathbb R$. Let $f:\mathbb R\to\mathbb C$ be smooth with compact support contained in $(a^2,b^2)$. For $t>0$ and $x\in\mathbb R^n$ with $|x|<2at$, define the momentum-space function

$$
K_{t,x}(p)=(2\pi)^{-n/2}e^{i(t|p|^2-p\cdot x)}\overline{f(|p|^2)},\qquad p\in\mathbb R^n.
$$

Let $P_D$ be the spectral measure of the dilation generator with convention $(e^{-isD}u)(p)=e^{-ns/2}u(e^{-s}p)$, and let $\mathcal M$ be the radial Mellin transform with kernel $(2\pi)^{-1/2}r^{n/2-1-i\lambda}$ against $dr$. Write $S^{n-1}$ for the Euclidean unit sphere and $d\sigma$ for the spherical measure in the Lebesgue polar-coordinate formula $dp=r^{n-1}dr\,d\sigma(\omega)$. Then

$$
\bigl\|P_D(( -\infty,-R))K_{t,x}\bigr\|_{L^2(\mathbb R^n)}^2
=\int_{-\infty}^{-R}\int_{S^{n-1}}\bigl|(\mathcal M K_{t,x})(\lambda,\omega)\bigr|^2\,d\sigma(\omega)\,d\lambda.
$$

## Depends on

- [Incoming and outgoing dilation subspaces](incoming-and-outgoing-dilation-subspaces.md)
- [Radial Mellin transform on Euclidean space](radial-mellin-transform-on-euclidean-space.md)
- [Spectral integration against a projection-valued measure](../../../../operator-theory/spectral-theory/spectral-measures-and-integrals/spectral-integration-against-a-pvm.md)

## Proof depends on

- [Mellin diagonalization of the dilation generator](mellin-diagonalization-of-the-dilation-generator.md)

## Sources

- Gerald Teschl, *Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*, 2nd ed., American Mathematical Society, Graduate Studies in Mathematics 157 (2014), ISBN 978-1-4704-1704-8, §12.2, proof of Lemma 12.5, kernel definition on p. 287 and projected-norm identity immediately before (12.28) on p. 288.
