# Finite sums of translates for interval Schrödinger flow at rational times

Fix $L,\kappa>0$ and let $U(t)$ be the $L^2(0,L;\mathbb C)$ evolution for $u_t=i\kappa u_{xx}$, with homogeneous Dirichlet conditions at both ends or homogeneous Neumann conditions at both ends. That is, $U(t)$ multiplies the mode $\sin(n\pi x/L)$, $n\ge1$ (Dirichlet), or $\cos(n\pi x/L)$, $n\ge0$ (Neumann), by $\exp(-i\kappa(n\pi/L)^2t)$. Write $F$ for the odd (Dirichlet) or even (Neumann) extension of the initial datum $f$ to the circle of length $2L$. Set $T=2L^2/(\kappa\pi)$. For integers $p$ and $q\ge1$, the solution at time $pT/q$ is a finite sum of translates of $F$, restricted back to $0<x<L$:

$$
 U(pT/q)f(x)=\sum_{r=0}^{q-1} c_r F(x-2Lr/q),\qquad
 c_r=\frac1q\sum_{j=0}^{q-1}\exp\!\left(\frac{2\pi i}{q}(jr-pj^2)\right).
$$

These are $L^2$ equalities; no endpoint values of the initial datum are required. In particular $U(T)f=f$. With $Rf(x)=f(L-x)$ and $\sigma=-1$ for Dirichlet or $+1$ for Neumann, the half-period and quarter-period formulas are

$$
 U(T/2)f=\sigma Rf,\qquad U(T/4)f=\frac{1-i}{2}f+\sigma\frac{1+i}{2}Rf.
$$

## Depends on

- [The circle $\mathbb{R}/2\pi\mathbb{Z}$](t.md)
- [The space $L^p$ of a measure](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Odd and even extensions from an interval to the circle of twice its length](odd-and-even-extensions-to-the-circle-of-length-2l.md): the extension $F$ of $f$.

## Proof depends on

- [The sine Hilbert basis of $L^2([0, 1])$](../../../../ordinary-differential-equations/boundary-value-problems-and-sturm-theory/green-s-operator-of-the-dirichlet-laplacian-on-0/sine-hilbert-basis.md): rescaled to $(0,L)$ and complexified, for the Dirichlet modes.
- [Change of variables on an injective differentiable image](../../../../../Analysis/real-functions/multivariable-calculus/integration-in-several-variables/change-of-variables-on-an-injective-differentiable-image.md): $x=Ly$ carries the sine basis of $L^2(0,1)$ to $\sqrt{2/L}\sin(n\pi x/L)$ in $L^2(0,L)$.
- [The cosines $\cos(n\pi x/L)$, $n\ge0$, form an orthogonal basis of $L^2(0,L)$](cosine-orthogonal-basis-of-an-interval.md): for the Neumann modes.
- [Odd and even extensions from an interval to the circle of twice its length](odd-and-even-extensions-to-the-circle-of-length-2l.md): $F$, and the expansion of the modes in the characters $e^{in\pi x/L}$.
- [Fourier Hilbert basis on a circle](../../fourier-basis-of-the-circle/basis.md): with $T=2L$, for the expansion of $F$.
- [Fourier inversion on a finite abelian group](../../../discrete-fourier-analysis/fourier-transform-on-finite-abelian-groups/dft-inversion.md): on $\mathbb Z/q\mathbb Z$, for the coefficients $c_r$.
- [The reflection $x\mapsto L-x$ multiplies the $n$th Dirichlet and Neumann modes of $(0,L)$ by $\mp(-1)^n$](reflection-action-on-dirichlet-and-neumann-modes.md): for the half-period and quarter-period formulas.
- [Bounded diagonal operator on a Hilbert basis](../../../../../Analysis/operator-theory/integral-and-multiplication/diagonal-operators/diagonal-operator.md) and [Action of a diagonal operator on the basis](../../../../../Analysis/operator-theory/integral-and-multiplication/diagonal-operators/diagonal-operator-apply-basis.md): $U(t)$, and the circle evolution, are diagonal operators with coefficients of modulus one.
- [Fourier coefficient on the additive circle](../../fourier-basis-of-the-circle/coefficient.md) and [Normalized Haar measure on the additive circle](../../fourier-basis-of-the-circle/normalized-haar.md): with the substitution $y=x-a$ and the translation invariance of the measure, translation by $a$ multiplies the $n$th coefficient by $e^{-in\pi a/L}$.
- [Addition law for the complex exponential](../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/addition-law-for-the-complex-exponential.md): $e^{-in\pi(y+a)/L}=e^{-in\pi a/L}e^{-in\pi y/L}$.
- [Exponentiating a residue class](../../../discrete-fourier-analysis/the-standard-circle-character-of-a-cyclic-group/exponentiating-a-residue-class.md): the characters $j\mapsto e^{2\pi irj/q}$, $r=0,\dots,q-1$, of $\mathbb Z/q\mathbb Z$.
- Every additive character of $\mathbb Z/q\mathbb Z$ is one of these $q$ distinct characters, being determined by its value at $1$, a $q$th root of unity (plain text).

## Expansion

- Check the interval equation, its modal phases, the Dirichlet and Neumann modes and the periodic continuations against Victor Ivrii, *Partial Differential Equations*, §6.2.1, (6.2.1)–(6.2.9), printed pp. 213–214, Examples 4.2.1–4.2.2, (4.2.3)–(4.2.8), printed p. 132, and §§4.5.2–4.5.3, printed pp. 158–160.
- Check the rational-time kernel on the circle against M. Taylor, *The Schrödinger equation on spheres*, Pacific J. Math. 209 (2003), §2, (2.1)–(2.4), p. 146.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=224), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §6.2.1, (6.2.1)–(6.2.9), printed pp. 213–214, for the interval equation and its modal phases. Examples 4.2.1–4.2.2, (4.2.3)–(4.2.8), printed p. 132, give the Dirichlet and Neumann frequencies and modes; §§4.5.2–4.5.3, printed pp. 158–160, describe the even and odd periodic continuations.

- M. Taylor, *The Schrödinger equation on spheres*, Pacific J. Math. 209 (2003), §2, (2.1)–(2.4), p. 146. Taylor expresses the rational-time kernel on the circle as a finite sum of point masses with Gauss-sum coefficients. In the convention here take $m=-p$, $n=q$ and use the circle coordinate $πx/L$.

The passage to odd and even extensions for the Dirichlet and Neumann intervals, and the specializations to $q=1,2,4$, are derived here.
