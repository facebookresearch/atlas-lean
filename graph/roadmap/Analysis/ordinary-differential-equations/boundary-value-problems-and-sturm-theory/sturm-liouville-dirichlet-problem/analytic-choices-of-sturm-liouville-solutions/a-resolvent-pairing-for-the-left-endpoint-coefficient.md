# A resolvent pairing for the left endpoint coefficient

On $I=(a,b)$ take real coefficients $p^{-1},q,r\in L^1_{\rm loc}(I)$ with $p,r>0$ almost everywhere. Write $u^{[1]}=pu'$ and $\tau u=r^{-1}(-(u^{[1]})'+qu)$. Solutions and their quasi-derivatives are represented by locally absolutely continuous functions, and differential equations hold almost everywhere. Let $A$ be the real separated self-adjoint realization in $L^2(I,r\,dx)$. An endpoint solution means a nonzero solution of $(\tau-z)u=0$ square integrable near the specified end and satisfying its separated boundary condition if one is needed. In the limit-circle case the condition is $W_e(v,u)=0$, where $W_e$ is the one-sided limit of $v u^{[1]}-v^{[1]}u$ and $v$ is the fixed real boundary vector defining a nonzero functional on the maximal domain; at a limit-point end there is no additional trace condition. Suppose the right end $b$ is finite and regular ($p^{-1},q,r$ integrable up to $b$). Choose real initial trace pairs $(\sin\beta,-\cos\beta)$ and $(\cos\beta,\sin\beta)$ at $b$ for the solutions $u_b,v_b$, with the former satisfying the right condition. At $z\in\rho(A)$ normalize the left endpoint solution as $u_a=v_b+m(z)u_b$. Choose real compactly supported tests $h,g\in L^2(I,r\,dx)$ supported respectively to the left and right of a common interior point. Write $L_k(w)=\int_I k(x)w(x)r(x)\,dx$, using only the compact support of $k$. When $L_h(u_b)L_g(u_b)\ne0$,

$$m(z)=\frac{\langle h,(A-zI)^{-1}g\rangle-L_h(v_b)L_g(u_b)}{L_h(u_b)L_g(u_b)}.$$

The Hilbert product is linear in its second argument; the test integrals shown have no conjugation on the solution.

## Depends on

- [Spectrum and eigenvalues of a closed operator](../../../../operator-theory/eigenvalue-inequalities/trial-space-estimates-for-self-adjoint-operators/spectrum-and-eigenvalues-of-a-closed-operator.md)
- [Absolutely continuous function on an interval](../../../../../MeasureTheory/real-functions/absolutely-continuous-functions/absolute-continuity-on-an-interval/absolutely-continuous-on-interval.md)
- [The space $L^p$ of a measure](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Densely defined Hilbert operators and their adjoints](../../../../operator-theory/spectral-theory/densely-defined-hilbert-operators-and-adjoints.md)

## Proof depends on

- [Entire spectral dependence for prescribed interior data](entire-spectral-dependence-for-prescribed-interior-data.md): the regular-end solutions use the same integral system starting at $b$, since the coefficient norms are integrable there. The right trace pairs give $W(u_b,v_b)=1$. A left solution cannot be proportional to $u_b$ at a resolvent point: it would give an eigenfunction satisfying both conditions.
- [Cauchy–Schwarz inequality in an inner product space](../../../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md): the compactly supported integrations are finite. On the ordered test supports the kernel reduces to $u_a(z,x)u_b(z,y)$ because $W(u_b,u_a)=1$; insert $u_a=v_b+mu_b$ and solve the scalar identity.

## Expansion

Attach Lemma 9.7, (9.27)–(9.28), pp. 224–225: the resolvent kernel for this weighted separated problem is the product of its endpoint solutions divided by their ordered modified Wronskian. The real whole-line algebraic kernel is not that resolvent theorem.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=238), 2nd ed., AMS Graduate Studies in Mathematics 157, §9.2, Lemma 9.8, regular comparison endpoint, normalized pair and resolvent quotient in the proof on p. 226; Lemma 9.7, (9.27)–(9.28), pp. 224–225; modified Wronskian (9.5)–(9.6), p. 218.
