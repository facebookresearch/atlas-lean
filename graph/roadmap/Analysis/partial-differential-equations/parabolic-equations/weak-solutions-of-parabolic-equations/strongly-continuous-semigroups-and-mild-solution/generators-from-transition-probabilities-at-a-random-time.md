# Generators from transition probabilities at a symmetric random time

Fix a rate $\lambda>0$ and a nonzero separable complex Hilbert space $H$, with inner product linear in the second variable. An unknown self-adjoint operator $A$, possibly unbounded, evolves an input by $U_t=e^{-itA}$. For each labeled pair of unit vectors $x,y$, the observation is the **single number**

$$R_A(y,x)=\int_{\mathbb R}|\langle y,U_t x\rangle|^2\,\frac{\lambda}{2}e^{-\lambda|t|}\,dt.$$

Thus the time is neither recorded nor varied by the observer. Both signs of time occur with the same density. The input and detector rays may be chosen independently in the same fixed coordinates. The exact data determine the domain $D(A)$ and the generator up to precisely the alternatives $A\mapsto sA+cI$, $s\in\{-1,1\}$ and $c\in\mathbb R$. The sign and the shift are each global, not independently chosen on spectral subspaces.

**Stability and its metric.** Let $\mathcal S_2(H)$ be the Hilbert space of Hilbert–Schmidt operators on $H$: the bounded operators $X$ with $\sum_j\|Xe_j\|^2<\infty$ for an orthonormal basis $(e_j)$, with inner product $\langle X,Y\rangle_2=\operatorname{tr}(X^*Y)$. On $\mathcal S_2(H)$ define the bounded operator $K_AX=\int_{\mathbb R}e^{-itA}Xe^{itA}\,\tfrac{\lambda}{2}e^{-\lambda|t|}\,dt$, a Bochner integral in the Hilbert–Schmidt norm; the data $R_A$ determine $K_A$. For two bounded self-adjoint generators $A,B$ each of spectral diameter at most $D$, put $\epsilon=\|K_A-K_B\|_{\mathrm{HS}\to\mathrm{HS}}$. Then

$$\inf_{s=\pm1,\ c\in\mathbb R}\|B-sA-cI\|\le 2\sqrt{2}\,\lambda\big(1+D^2/\lambda^2\big)\sqrt\epsilon.$$

This is dimension independent and does not assume $A,B$ commute. The exponent, not the numerical prefactor, is sharp for each fixed $D>0$, already in dimension two. The estimate uses the norm of the difference of the two reconstructed channels; it does **not** replace that norm by the supremum of the errors in individual ray readings.

## Depends on

- [Infinitesimal generator of a one-parameter unitary group](../../../../operator-theory/spectral-theory/partial-hilbert-operators/unitary-evolution-and-product-formulas/generator-of-a-one-parameter-unitary-group.md)
- [Densely defined Hilbert operators and their adjoints](../../../../operator-theory/spectral-theory/densely-defined-hilbert-operators-and-adjoints.md)
- [The unitary exponential of a self-adjoint operator](../../../../operator-theory/spectral-theory/partial-hilbert-operators/unitary-evolution-and-product-formulas/unitary-exponential-and-its-domain.md)

## Proof depends on

- [Hilbert–Schmidt norm of a rank-one matrix](../../../../operator-theory/compact-and-fredholm/hilbert-schmidt-operators/hs-norm-sq-hs-rank-one.md)
- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../../../operator-theory/spectral-theory/spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md)
- [Fourier transforms determine finite signed measures](../../../../../MeasureTheory/measures/signed-measure-fourier-uniqueness/eq-of-integral-exp-eq.md)

## Expansion

A good expansion links:

- the Hilbert–Schmidt space $\mathcal S_2(H)$ of a general complex Hilbert space, with rank-one operators $xy^*$ and $\langle xy^*,X\rangle_2=\langle x,Xy\rangle$;
- polarization for rank-one operators: the projections $P_x=xx^*$ span every $xy^*$, so the data $R_A(y,x)=\langle P_y,K_AP_x\rangle_2$ determine $K_A$;
- the Fourier transform of the clock law: $\int_{\mathbb R}e^{-itw}\,\tfrac{\lambda}{2}e^{-\lambda|t|}\,dt=\lambda^2/(\lambda^2+w^2)$;
- the rank-one matrix elements $\langle xy^*,K_A^h\,xy^*\rangle_2=\iint\big(\lambda^2/(\lambda^2+(u-v)^2)\big)^h\,d\mu_x(u)\,d\mu_y(v)$, with $\mu_x$ the spectral measure of $A$ at a unit vector $x$;
- the domain test: a unit $x$ lies in $D(A)$ if and only if $\iint(u-v)^2\,d\mu_x(u)\,d\mu_x(v)<\infty$;
- a real function on a set is determined up to $f\mapsto\pm f+c$ by its pairwise distances $|f(x)-f(y)|$, with an approximate version for distances known up to an error;
- for bounded self-adjoint $A$, the identity $K_A=\lambda^2(\lambda^2+C_A^2)^{-1}$, where $C_AX=AX-XA$ on $\mathcal S_2(H)$.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=76), AMS Graduate Studies in Mathematics 157 (2014), §3.1, (3.26) and Theorem 3.2, printed pp. 103–104, for the spectral multiplier domain and integrals; §5.1, Theorems 5.1(i) and 5.3, printed pp. 145–148, for the unitary group of a self-adjoint operator and the converse generator theorem.
- The main result is derived here.
