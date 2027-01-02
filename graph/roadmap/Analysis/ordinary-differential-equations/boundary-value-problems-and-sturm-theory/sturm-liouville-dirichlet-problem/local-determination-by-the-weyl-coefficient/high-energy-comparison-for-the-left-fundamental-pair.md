# High-energy comparison for the left fundamental pair

Take $-u''+qu=zu$ on $(a,b)$, with a real locally integrable potential integrable up to the finite regular endpoint $a$. Use solutions with $u,u'$ locally absolutely continuous and the equation holding almost everywhere. Let $c_0,s_0$ have initial pairs $(1,0)$ and $(0,1)$ at $a$, respectively, in the order (value, derivative). Fix $d\in(a,b)$ and write $h=x-a$. Let $\kappa=\sqrt{-z}$, with the principal square root (in particular $\operatorname{Re}\kappa>0$ off the nonnegative real axis). As $|z|\to\infty$, uniformly for $a<x<d$,

$$c_0(z,x)=\cosh(\kappa h)+O\bigl(|\kappa|^{-1}e^{h\operatorname{Re}\kappa}\bigr),\qquad s_0(z,x)=\frac{\sinh(\kappa h)}{\kappa}+O\bigl(|\kappa|^{-2}e^{h\operatorname{Re}\kappa}\bigr).$$

The exponential bounds are additive errors; they are not relative error statements near a zero of the comparison solution.

## Depends on

- [The space $L^p$ of a measure](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Absolutely continuous function on an interval](../../../../../MeasureTheory/real-functions/absolutely-continuous-functions/absolute-continuity-on-an-interval/absolutely-continuous-on-interval.md)

## Proof depends on

- [Carathéodory solutions of linear systems with locally integrable inputs](../../../linear-systems-and-fundamental-matrices/caratheodory-solutions-of-linear-systems-with-locally-integrable-inputs.md): at fixed $z$ use the constant free first-order system for $(u,u')$, treating $qu$ as integrable forcing on $[a,d]$; take real and imaginary parts to use the real matrix formula.
- [Gronwall inequality in integral form](../../../existence-and-uniqueness-of-solutions/gronwall-inequality/gronwall-inequality-integral-form.md): the linked scalar Gronwall bound has a constant coefficient; to apply it with an integrable potential one first reparametrizes the weighted Volterra inequality by the cumulative integral of $1+|q|$. This reparametrization is one way to use the linked bound; Problem 9.12 hints at the exponential weighting.
- [Weighted Volterra identity for left-endpoint solutions](weighted-left-volterra-identity.md)

## Expansion

Estimate the weighted Volterra kernel uniformly for $a\le t\le x\le d$, then use the linked integral Gronwall inequality to bound the weighted solutions at orders $1$ for initial data $(1,0)$ and $|\kappa|^{-1}$ for initial data $(0,1)$. Insert these bounds back into the Volterra integral and remove the weight to obtain the additive errors of orders $|\kappa|^{-1}e^{(x-a)\operatorname{Re}\kappa}$ and $|\kappa|^{-2}e^{(x-a)\operatorname{Re}\kappa}$, respectively, uniformly up to the fixed cut $d$ (Lemma 9.18, (9.77)).

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=251), 2nd ed., AMS Graduate Studies in Mathematics 157, §9.4, opening conventions on p. 238 and Lemma 9.18, (9.77), p. 239; (9.45) on p. 234 fixes the initial normalization. The proof of the stated lemma is posed as Problem 9.12, with the integral-equation hint on p. 241.
