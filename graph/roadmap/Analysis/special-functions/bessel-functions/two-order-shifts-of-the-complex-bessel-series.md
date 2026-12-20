# Differentiation shifts the order of the first-kind Bessel series

Let $\nu\in\mathbb C$. On an open region not containing zero, fix a logarithm branch $L$. Write $z^w=\exp(wL(z))$ and use $L(z)-\log 2$ for powers of $z/2$. Define $J_\nu$ by the series with terms $(-1)^k(z/2)^{2k+\nu}/(k!\,\Gamma(k+\nu+1))$, taking $1/\Gamma(w)=0$ whenever $w$ is a pole of $\Gamma$. With this same branch for all orders,

$$
\frac{d}{dz}(z^\nu J_\nu)=z^\nu J_{\nu-1},\qquad \frac{d}{dz}(z^{-\nu}J_\nu)=-z^{-\nu}J_{\nu+1}.
$$

The neighboring orders determine the derivative for every order, and the function value when $\nu\ne0$:

$$
2\nu J_\nu=z(J_{\nu-1}+J_{\nu+1}),\qquad 2J_\nu^{\prime}=J_{\nu-1}-J_{\nu+1}.
$$

The undifferentiated, multiplied identity also holds for all principal **values**, including the cut and zero, with $J_0(0)=1$ and $J_\nu(0)=0$ for $\nu\ne0$. This last assertion does not claim a principal-branch derivative on the cut.

## Depends on

- [Bessel function of the first kind](bessel-j.md): use the displayed first-kind series and its reciprocal-gamma convention; allowing complex order and a chosen logarithm is specified here rather than assumed from the real-order definition.
- [Branch of the complex logarithm](../elementary-transcendental-functions/exponentials-logarithms-and-powers/the-principal-logarithm-of-a-product/branch-of-the-complex-logarithm.md): using one logarithm throughout makes the adjacent powers consistent.

## Proof depends on

- [Recurrence of the gamma function](../gamma-function/gamma-function-recurrence.md): write $E(w)=1/\Gamma(w)$ off the poles, zero at the poles. Then $E(w)=wE(w+1)$ everywhere: at zero the factor $w$ vanishes, and at the negative integers both sides vanish. Put $a_k(\nu)=(-1)^k 2^{-2k-\nu}E(k+\nu+1)/k!$. Coefficient comparison now gives $2(k+\nu)a_k(\nu)=a_k(\nu-1)$ and $2k a_k(\nu)=-a_{k-1}(\nu+1)$, with $a_{-1}=0$.
- [Termwise differentiation of locally normally convergent holomorphic series](../../sequences-and-series/convergence/uniform-convergence/normal-convergence-of-series-of-functions/has-deriv-at-tsum.md): on any compact neighborhood inside the branch, the two weighted Bessel series converge normally. Indeed, after the possible initial zeros, successive terms have modulus ratio $|z|^2/(4(k+1)|k+\nu+1|)$, uniformly tending to zero there. Differentiate term by term and use the two coefficient identities; in the second derivative identity reindex the terms with $k\ge1$.
- [Derivative of a logarithm branch](../elementary-transcendental-functions/exponentials-logarithms-and-powers/the-principal-logarithm-of-a-product/derivative-of-a-logarithm-branch.md): since $L^{\prime}(z)=1/z$, expanding the product derivatives gives $J_\nu^{\prime}+(\nu/z)J_\nu=J_{\nu-1}$ and $J_\nu^{\prime}-(\nu/z)J_\nu=-J_{\nu+1}$. Their difference and sum give the two displayed recurrences. At a nonzero point of the cut choose a local branch taking the principal logarithm value at that point; no neighborhood equality with the principal branch across the cut is needed for the value identity. At zero each side of the multiplied identity is zero under the stated convention.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=216), AMS Graduate Studies in Mathematics 157 (2014), §7.5, Problem 7.13, printed p. 204. The two derivative shifts and the sum and difference recurrences are posed as an exercise in parts (i)–(iii). The branch specification and check of the multiplied identity at zero make the interpretation explicit.
- Pinned mathlib4: [`Complex.two_mul_self_mul_besselJ`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Bessel.lean#L120-L137) is the multiplied sum recurrence for all complex orders and pointwise principal values. See also [`Complex.besselJ_zero`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Bessel.lean#L117-L118) for the convention at zero. The recurrence declaration does not state either branch derivative.
