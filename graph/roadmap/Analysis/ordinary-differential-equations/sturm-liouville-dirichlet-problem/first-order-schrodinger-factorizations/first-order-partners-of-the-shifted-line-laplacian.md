# First-order partners of the shifted Laplacian on the line

On $L^2(\mathbb R)$ fix $\kappa>0$ and $H_0=-d^2/dx^2+\kappa^2$ on $H^2(\mathbb R)$. Consider real $C^1$ coefficients $\phi$ on the whole line such that the factors $A=-d/dx+\phi$ and $A^*=d/dx+\phi$ satisfy $H_0=AA^*$. There are two possibilities for the reversed product $H_1=A^*A$:

- For $\phi\equiv\kappa$ or $\phi\equiv-\kappa$, one has $H_1=H_0$.
- Otherwise there is an $h\in\mathbb R$ with $\phi(x)=-\kappa\tanh(\kappa(x-h))$. The reversed product is then

$$
H_1=-\frac{d^2}{dx^2}+\kappa^2-2\kappa^2\operatorname{sech}^2(\kappa(x-h)).
$$

Every coefficient listed gives such a factorization. In every case $D(A)=D(A^*)=H^1(\mathbb R)$ and $D(AA^*)=D(A^*A)=H^2(\mathbb R)$.

## Depends on

- [Densely defined Hilbert operators and their adjoints](../../../operator-theory/spectral-theory/densely-defined-hilbert-operators-and-adjoints.md): the factors are Hilbert adjoints with their full operator domains; the domain of each product requires that the output of its right factor belong to the domain of its left factor.
- [Completeness of Sobolev spaces on open domains](../../../function-spaces/sobolev-spaces-and-variational-foundations/completeness-of-sobolev-spaces-on-domains.md): $H^j(\mathbb R)$ consists of $L^2$ classes whose weak derivatives through order $j$ are in $L^2$. No finite-endpoint boundary conditions enter.

## Proof depends on

- [Picard–Lindelöf theorem with an explicit existence interval](../../picard-iteration/picard-lindelof-theorem.md): multiplication on smooth compactly supported tests gives the potentials $\phi^2-\phi^\prime$ in $AA^*$ and $\phi^2+\phi^\prime$ in $A^*A$. Set $w(x)=\exp(-\int_0^x\phi(t)\,dt)>0$. The first product has the required potential precisely when $w^{\prime\prime}=\kappa^2 w$. The exponentials $e^{\pm\kappa x}$ furnish arbitrary Cauchy data and uniqueness gives $w=a e^{\kappa x}+b e^{-\kappa x}$. Looking at both infinite ends shows $a,b\ge0$, and they cannot both vanish. With one coefficient zero, $-w^\prime/w$ is constant. With both positive, $w=2\sqrt{ab}\cosh(\kappa(x-h))$ for $h=(2\kappa)^{-1}\log(b/a)$. Differentiating gives the stated partner, and substituting back verifies each possibility.
- [Weak derivative](../../../function-spaces/sobolev-embedding-theorem/is-weak-deriv.md): all these coefficients and their first derivatives are bounded. On $H^1$ the derivative is closed and its adjoint is minus the derivative on $H^1$: testing against compactly supported smooth functions forces the distributional derivative of an adjoint-domain vector to belong to $L^2$, and integration by parts on $H^1$ gives the converse by density. Real bounded multiplication therefore gives the displayed adjoint on the same domain. Multiplication by $\phi$ maps $H^1$ to $H^1$ by the product rule. Thus for $f\in H^1$, either first-order expression lies in $H^1$ exactly when $f^\prime\in H^1$, i.e. when $f\in H^2$. This proves equality as operators, not only on tests.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=227), 2nd ed., AMS Graduate Studies in Mathematics 157, §8.4, Problem 8.3, printed p. 215, with the factor order and notation from the preceding Problem 8.2. Computing the reversed product and identifying the domains for a positive constant potential is posed as an exercise in Problem 8.3. For the interval Sobolev domains see §2.7, (2.117), (2.120)–(2.121), p. 95.
