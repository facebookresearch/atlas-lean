# First-order partners of the shifted Laplacian on the line

On $L^2(\mathbb R)$ fix $\kappa>0$ and $H_0=-d^2/dx^2+\kappa^2$ on $H^2(\mathbb R)$. Consider real $C^1$ coefficients $\phi$ on the whole line such that the factors $A=-d/dx+\phi$ and $A^*=d/dx+\phi$ satisfy $H_0=AA^*$ on smooth compactly supported functions, that is, $A(A^*f)=H_0f$ for every $f\in C_c^\infty(\mathbb R)$ (equivalently $\phi^2-\phi'=\kappa^2$). There are two possibilities for the reversed product $H_1=A^*A$:

- For $\phi\equiv\kappa$ or $\phi\equiv-\kappa$, one has $H_1=H_0$.
- Otherwise there is an $h\in\mathbb R$ with $\phi(x)=-\kappa\tanh(\kappa(x-h))$. The reversed product is then, with $\operatorname{sech}=1/\cosh$,

$$
H_1=-\frac{d^2}{dx^2}+\kappa^2-2\kappa^2\operatorname{sech}^2(\kappa(x-h)).
$$

Each of these coefficients gives such a factorization. In every case, with $A$ on its maximal domain $\{f\in L^2(\mathbb R):-f'+\phi f\in L^2(\mathbb R)\}$ (distributional derivative), its Hilbert adjoint is $d/dx+\phi$ on $H^1(\mathbb R)$, $D(A)=D(A^*)=H^1(\mathbb R)$, and the operator products satisfy $AA^*=H_0$ and $A^*A=H_1$ with $D(AA^*)=D(A^*A)=H^2(\mathbb R)$.

## Depends on

- [Densely defined Hilbert operators and their adjoints](../../../../operator-theory/spectral-theory/densely-defined-hilbert-operators-and-adjoints.md)
- [Completeness of Sobolev spaces on open domains](../../../../function-spaces/sobolev-spaces-and-variational-foundations/completeness-of-sobolev-spaces-on-domains.md)
- [Sobolev class `W^{k,p}(U)`](../../../../function-spaces/sobolev-classes-on-space-time-cylinders/mem-sobolev-on.md)
- [L^p spaces](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/README.md)
- [Continuous differentiability on a set](../../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Complex hyperbolic tangent](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-hyperbolic-tangent.md)
- [Complex hyperbolic cosine](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-hyperbolic-cosine.md)

## Proof depends on

- [Weak derivative](../../../../function-spaces/sobolev-embedding-theorem/is-weak-deriv.md)

## Expansion

A good expansion links:

- the Riccati reduction: a real $C^1$ coefficient $\phi$ satisfies $\phi^2-\phi'=\kappa^2$ exactly when $\phi=-w'/w$ for a positive $C^2$ solution $w$ of $w''=\kappa^2w$ (no page yet);
- the general real solution $w=ae^{\kappa x}+be^{-\kappa x}$ of $w''=\kappa^2w$ (no page yet);
- density of $C_c^\infty(\mathbb R)$ in $L^2(\mathbb R)$ and in $H^1(\mathbb R)$ (no page yet);
- the product rule in $H^1(\mathbb R)$ for a $C^1$ multiplier with bounded derivative, and integration by parts $\int f'g=-\int fg'$ for $f,g\in H^1(\mathbb R)$ (no page yet);
- [Weak derivative](../../../../function-spaces/sobolev-embedding-theorem/is-weak-deriv.md) and [Densely defined Hilbert operators and their adjoints](../../../../operator-theory/spectral-theory/densely-defined-hilbert-operators-and-adjoints.md), for identifying the adjoint of $A$ and the domains of $AA^*$ and $A^*A$.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=227), 2nd ed., AMS Graduate Studies in Mathematics 157, §8.4, Problem 8.3, printed p. 215, for the setting (a positive constant potential and its reversed product $H_1$), with the factor order and notation from the preceding Problem 8.2; §2.7, (2.117), (2.120)–(2.121), p. 95, for Sobolev spaces on intervals, infinite endpoints included. F. Cooper, A. Khare and U. Sukhatme, *Supersymmetry and quantum mechanics*, Phys. Rep. 251 (1995), 267–385, §2, (3)–(7) and (32)–(33), p. 18 of arXiv:hep-th/9405029v2, give the Riccati factorization and the hyperbolic-secant-squared partner of a constant potential. With their superpotential coefficient $-\kappa$ and scale $\kappa$, translation gives the nonconstant partner on this page. Exhaustiveness of the three global $C^1$ families and the operator-domain conclusion are derived here.
