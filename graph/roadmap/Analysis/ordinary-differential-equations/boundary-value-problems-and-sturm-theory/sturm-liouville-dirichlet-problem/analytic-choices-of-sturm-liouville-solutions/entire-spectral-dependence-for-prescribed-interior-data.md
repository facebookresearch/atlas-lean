# Entire spectral dependence for prescribed interior data

On $I=(a,b)$ take real coefficients $p^{-1},q,r\in L^1_{\rm loc}(I)$ with $p,r>0$ almost everywhere. Write $u^{[1]}=pu'$ and $\tau u=r^{-1}(-(u^{[1]})'+qu)$. Solutions and their quasi-derivatives are represented by locally absolutely continuous functions, and differential equations hold almost everywhere. Fix $c\in I$, complex numbers $\alpha,\beta$ and a forcing $g$ with $rg\in L^1_{\rm loc}(I)$, all independent of $z$. For every $z\in\mathbb C$ there is exactly one solution of $(\tau-z)u=g$ with $u(c)=\alpha$ and $u^{[1]}(c)=\beta$. For each fixed $x\in I$, its value $u(z,x)$ is an entire function of $z$. No square-integrability condition at either endpoint is part of this initial value problem.

## Depends on

- [The space $L^p$ of a measure](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Entire functions](../../../../complex-analysis/entire-functions/growth-of-entire-functions-along-continua/entire.md)
- [Absolutely continuous function on an interval](../../../../../MeasureTheory/real-functions/absolutely-continuous-functions/absolute-continuity-on-an-interval/absolutely-continuous-on-interval.md): apply absolute continuity on each compact subinterval, not up to an arbitrary singular endpoint.

## Proof depends on

- [Oriented interval integral](../../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md): the integral equation for the initial data.
- [Fundamental theorem of calculus for absolutely continuous functions](../../../../../MeasureTheory/real-functions/absolutely-continuous-functions/fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md): integrate the system for $Y=(u,u^{[1]})$, whose derivative has components $p^{-1}u^{[1]}$ and $(q-zr)u-rg$. This gives $Y=w+K_zY$ with $w=(\alpha,\beta-\int_c^x rg)$ and $K_zY$ the oriented integral of the coefficient matrix times $Y$.
- [Weierstrass M-test: normal convergence implies uniform convergence](../../../../sequences-and-series/convergence/uniform-convergence/normal-convergence-of-series-of-functions/tendsto-uniformly-on-tsum-nat.md): on a compact spatial interval and a compact set of parameters, dominate the matrix norm by one integrable function. If its integral is $M$, ordered iteration gives $\|K_z^n\|\le M^n/n!$ by integration over the ordered simplex. The series $\sum K_z^nw$ converges uniformly and solves the equation; applying the bound to a difference $Y=K_z^nY$ gives uniqueness. Reverse the integration orientation to the left of $c$.
- [Locally uniform limits of holomorphic functions are holomorphic](../../../../complex-analysis/cauchy-theory/locally-uniform-limit-of-holomorphic.md): the coefficient matrix is affine in the parameter. Each partial sum at fixed position is polynomial in that parameter, and the convergence is uniform on its compact sets.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=230), 2nd ed., AMS Graduate Studies in Mathematics 157, §9.1, coefficient conditions (9.1)–(9.2), pp. 217–218, and Theorem 9.1, (9.8)–(9.9), with the compact-interval iteration on pp. 218–219; the forcing sign follows from (9.1) and is also explicit in the verification of Lemma 9.2, p. 220.
