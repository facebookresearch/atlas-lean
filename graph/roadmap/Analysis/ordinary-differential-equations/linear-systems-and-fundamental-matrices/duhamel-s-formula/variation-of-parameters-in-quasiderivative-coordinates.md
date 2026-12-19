# Variation of parameters in quasiderivative coordinates

On an open interval $I$ suppose $1/p,q,r$ are real and locally integrable, with $p,r>0$ almost everywhere. Write $u^{[1]}=pu'$ and $\tau u=r^{-1}(-(u^{[1]})'+qu)$. Use solutions for which $u$ and $u^{[1]}$ have locally absolutely continuous representatives; derivatives in the equation are taken almost everywhere. Let $z\in\mathbb C$, $c\in I$, and $rg\in L^1_{\mathrm{loc}}(I)$. Suppose $u_1,u_2$ solve $(\tau-z)u=0$ and their modified Wronskian $u_1u_2^{[1]}-u_1^{[1]}u_2$ is one.

All solutions of $(\tau-z)f=g$ are obtained by choosing $\alpha,\beta\in\mathbb C$ and putting

$$A(x)=\alpha+\int_c^x u_2(t)g(t)r(t)\,dt,\qquad B(x)=\beta-\int_c^x u_1(t)g(t)r(t)\,dt,$$

$$f=u_1 A+u_2B,\qquad f^{[1]}=u_1^{[1]} A+u_2^{[1]}B.$$

Every choice of $\alpha,\beta$ gives a solution: almost everywhere $u_1A'+u_2B'=0$, and $u_1^{[1]}A'+u_2^{[1]}B'=-rg$ because the modified Wronskian is one, so differentiating the two formulas gives $pf'=f^{[1]}$ and $(f^{[1]})'=(q-zr)f-rg$.

If the two initial columns $(u_j(c),u_j^{[1]}(c))$ are $(1,0)$ and $(0,1)$ respectively, then $(\alpha,\beta)=(f(c),f^{[1]}(c))$.

## Depends on

- [Absolutely continuous function on an interval](../../../../MeasureTheory/real-functions/absolutely-continuous-functions/absolute-continuity-on-an-interval/absolutely-continuous-on-interval.md): apply this regularity on every compact subinterval to the functions and their quasiderivatives.
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md): the local primitives exist because the homogeneous solutions are bounded on compact intervals and $rg$ is locally integrable.

## Proof depends on

- [Fundamental theorem of calculus for absolutely continuous functions](../../../../MeasureTheory/real-functions/absolutely-continuous-functions/fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md): for an existing solution invert the two columns: $A=f u_2^{[1]}-f^{[1]}u_2$ and $B=u_1 f^{[1]}-u_1^{[1]} f$. Their almost-everywhere derivatives are $u_2rg$ and $-u_1rg$. Apply the interval theorem to real and imaginary parts to recover the primitives.
- [Product rule for partial derivatives](../../../../Probability/stochastic-calculus/fokker-planck-equation/pderiv-mul.md): on intervals use the one-dimensional real product rule on the real and imaginary components of each complex product, almost everywhere.
- [Wronskian increment for a forced Sturm–Liouville equation](wronskian-increment-for-forced-sturm-liouville.md): apply the identity with $u=u_2$ and $u=u_1$ to recover the increments of $A=-W(u_2,f)$ and $B=W(u_1,f)$, respectively.

## Expansion


The Wronskian increment recovers the two integral coefficients from an existing solution. To justify the converse construction on each compact subinterval, attach the closure of absolute continuity under products and the theorem that the primitive of an integrable function is absolutely continuous with that function as its derivative almost everywhere.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=231), 2nd ed., AMS Graduate Studies in Mathematics 157, §9.1, (9.1)–(9.2) and coefficient assumptions, p. 217; modified Wronskian (9.5), p. 218; Lemma 9.2, (9.10), p. 219 and its verification on p. 220. The displayed formula for the derivative is multiplied by $p$ to write the second row in quasiderivative coordinates.
- Pinned Mathlib gives [absolute continuity of products via scalar multiplication](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Function/AbsolutelyContinuous.lean#L273-L278), [the product rule](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/Deriv/Mul.lean#L254-L258), and [almost-everywhere differentiation of interval primitives](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/IntervalIntegral/LebesgueDifferentiationThm.lean#L67-L73). For continuity of the primitives, apply the [real absolute-continuity theorem](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Function/AbsolutelyContinuous.lean#L451-L455) componentwise.
