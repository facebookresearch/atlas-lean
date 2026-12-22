# Flow-direction block in the period derivative

For a nonconstant periodic orbit split the state space at $x_0$ as $T_{x_0}\Sigma\oplus\mathbb R f(x_0)$. Choose a basis of the section tangent space followed by $f(x_0)$. In this basis the derivative $M$ of the time-$T$ map has the form

$$M=\begin{pmatrix} A&0\\ \ell&1\end{pmatrix},$$

where $A$ is the matrix of the derivative of the return map on the section and $\ell$ is a row. No vanishing of $\ell$ is required.

## Depends on

- [Fixed-time and section-return linearizations](fixed-time-and-section-return-linearizations.md)

## Proof depends on

- [Derivative of a variable-time section return](derivative-of-a-variable-time-section-return.md)
- [Composition of flow maps](../../../Geometry/differential-geometry/differentiable-manifolds/integral-curves/integral-curves-of-vector-fields/maximal-mflow-add.md)
- [Joint differentiability of the solutions](../../../Analysis/ordinary-differential-equations/dependence-on-initial-data/has-fderiv-at-solutions.md)

## Expansion

Attach the velocity identity (12.6) at one period, obtained by differentiating the flow composition in Lemma 12.1, p. 316; it gives the final column in the block calculation on p. 318.

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=329), AMS Graduate Studies in Mathematics 140, author’s preliminary version, §12.2, Theorem 12.4, pp. 317–318, block matrix at the end of the proof; §12.1, Lemma 12.1 and (12.8), p. 316.
