# Generators from transition probabilities at a symmetric random time

Fix a rate $\lambda>0$ and a nonzero complex Hilbert space $H$. An unknown self-adjoint operator $A$, possibly unbounded, evolves an input by $U_t=e^{-itA}$. For each labeled pair of unit vectors $x,y$, the observation is the **single number**

$$R_A(y,x)=\int_{\mathbb R}|\langle y,U_t x\rangle|^2\,\frac{\lambda}{2}e^{-\lambda|t|}\,dt.$$

Thus the time is neither recorded nor varied by the observer. Both signs of time occur with the same density. The input and detector rays may be chosen independently in the same fixed coordinates. The exact data determine the domain $D(A)$ and the generator up to precisely the alternatives $A\mapsto sA+cI$, $s\in\{-1,1\}$ and $c\in\mathbb R$. The sign and the shift are each global, not independently chosen on spectral subspaces.

**Stability and its metric.** Let $K_A$ denote the bounded operator on the Hilbert space of Hilbert–Schmidt operators determined by these data below. For two bounded self-adjoint generators $A,B$ each of spectral diameter at most $D$, put $\epsilon=\|K_A-K_B\|_{\mathrm{HS}\to\mathrm{HS}}$. Then

$$\inf_{s=\pm1,\ c\in\mathbb R}\|B-sA-cI\|\le 2\sqrt{2}\,\lambda\big(1+D^2/\lambda^2\big)\sqrt\epsilon.$$

This is dimension independent and does not assume $A,B$ commute. The exponent, not the numerical prefactor, is sharp for each fixed $D>0$, already in dimension two. The estimate uses the norm of the difference of the two reconstructed channels; it does **not** replace that norm by the supremum of the errors in individual ray readings.

## Depends on

- [Infinitesimal generator of a one-parameter unitary group](../../../operator-theory/spectral-theory/partial-hilbert-operators/unitary-evolution-and-product-formulas/generator-of-a-one-parameter-unitary-group.md): the sign convention for a self-adjoint generator gives $U_t=e^{-itA}$. The group is strongly continuous on all of $H$; differentiability of the vector orbit is not presumed for an arbitrary measured ray. Inner products are linear in the second variable. A scalar shift multiplies every amplitude at a given time by a phase, and negating $A$ changes $t$ to $-t$, preserving the clock integral. These operations do not change the domain.

## Proof depends on

- [Hilbert–Schmidt norm of a rank-one matrix](../../../operator-theory/compact-and-fredholm/hilbert-schmidt-operators/hs-norm-sq-hs-rank-one.md): write $X_{xy}=xy^*$ for the map $h\mapsto x\langle y,h\rangle$, $P_x=xx^*$ for unit $x$, and use $\langle X,Y\rangle_2=\operatorname{tr}(X^*Y)$. A rank-one operator has Hilbert–Schmidt norm $\|x\|\|y\|$, directly by Parseval. Conjugations $V_t X=U_t X U_t^*$ are unitary on this space and strongly continuous: $V_t X_{xy}=X_{U_t x,U_t y}$ gives continuity on rank-one operators; finite ranks are dense by truncating a Hilbert–Schmidt matrix on finite row and column sets, and the conjugations are isometries. With $d\ell_\lambda=(\lambda/2)e^{-\lambda|t|}dt$, the vector integral $K_A X=\int V_tX\,d\ell_\lambda(t)$ therefore exists and has norm at most $\|X\|_2$.

The measurements are $\langle P_y,K_A P_x\rangle_2$. The complex linear span of the $P_x$ contains every rank-one matrix: applying the complex polarization identity to $z\mapsto zz^*$ gives the two cross terms $xy^*$ and $yx^*$ separately from the squares of $x\pm y$ and $x\pm i y$, with their known norm factors. Thus all matrix elements on dense finite-rank subspaces are known, fixing the bounded operator $K_A$, even though its inverse need not be bounded. The self-adjoint generator $C$ of $V_t$ given by Stone's theorem gives the interpretation $K_A=(I+C^2/\lambda^2)^{-1}$ by integration of $e^{-itu}$ against the clock law. Below we obtain the inverse-form data directly on rank-one operators as well, without assigning an unbounded commutator to an arbitrary rank-one matrix.
- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../../operator-theory/spectral-theory/unbounded-self-adjoint-and-trace-class-operators.md): let $\mu_x$ be the scalar spectral probability of $A$ at a unit vector $x$. For unit $x,y$, $\langle X_{xy},V_tX_{xy}\rangle_2$ is the product of $\langle x,U_tx\rangle$ and $\overline{\langle y,U_ty\rangle}$. Its spectral representation is the characteristic integral of $u-v$ under $d\mu_x(u)d\mu_y(v)$. The one-dimensional clock Fourier multiplier is $k(w)=\lambda^2/(\lambda^2+w^2)$, by summing the two elementary half-line exponential integrals. For an explicit data-only formula set

$$Q_A(x,y)=\lambda^2\sum_{j=1}^\infty\langle X_{xy},(I-K_A)^j X_{xy}\rangle_2\quad\text{in }[0,\infty].$$

Indeed the $h$-th power $K_A^h$ averages the group at the sum of $h$ independent clock times (Fubini with unitary norm bound). Its rank-one matrix element integrates $k(u-v)^h$, also for $h=0$. The binomial formula therefore replaces $(I-K_A)^j$ by $(1-k(u-v))^j$ in that matrix element. Summing by monotone convergence and evaluating the geometric sum yields

$$Q_A(x,y)=\iint (u-v)^2\,d\mu_x(u)d\mu_y(v).$$

This is the extended positive quadratic form of $\lambda^2(K_A^{-1}-I)$, not a requirement that $X_{xy}$ belong to the operator domain of $K_A^{-1}$. The positive resolvent has no kernel, but zero may be in its spectrum. The series works at infinite values and never subtracts divergent individual moments.

A unit $x$ belongs to $D(A)$ exactly when $Q_A(x,x)<\infty$. For sufficiency choose $M>0$ with $\mu_x([-M,M])>0$. For $|u|\ge2M$ and $|v|\le M$, $|u-v|\ge|u|/2$, so a finite double integral implies a finite second moment of $\mu_x$. Necessity follows from $(u-v)^2\le2u^2+2v^2$; finiteness of the second moment is exactly the spectral domain test. This recovers all nonunit domain vectors by scaling and includes zero. When $x,y$ lie in this domain put $m_A(x)=\langle x,Ax\rangle$ on its unit sphere. Expanding only now, $Q_A(x,x)$ equals twice the variance in state $x$, and

$$d(x,y)^2:=Q_A(x,y)-\tfrac12Q_A(x,x)-\tfrac12Q_A(y,y)=(m_A(x)-m_A(y))^2.$$

The subtraction thus gives the pairwise distances of *labeled real numbers*. If any two labels $x_0,x_1$ have positive distance $a$, place their readings at $0,a$. Every remaining centered, oriented mean must be $(d(x,x_0)^2-d(x,x_1)^2+a^2)/(2a)$, by subtracting squared distances on the real line. This recovers all means modulo one orientation and origin. If all distances vanish, the quadratic form is scalar on the domain and the same conclusion holds without a reference pair. By homogeneity extend the unit means to the entire recovered domain, and polarize to obtain $\langle z,Ax\rangle$ for all $z,x$ there, modulo the same sign and scalar form. For each $x$ its operator value is determined by those inner products since the domain is dense. For a scalar form on its whole domain, self-adjointness also implies the scalar operator is defined on all of $H$ (it equals its full scalar adjoint). Together with the direct invariances, this proves the exact classification.
- [Fourier transforms determine finite signed measures](../../../../MeasureTheory/not-yet-classified/signed-measure-fourier-uniqueness/eq-of-integral-exp-eq.md): equivalently, the scalar spectral law of $C$ at $X_{xy}$ is the pushforward of $\mu_x\otimes\mu_y$ by $(u,v)\mapsto u-v$: their Fourier transforms agree by the matrix-element calculation. For the quantitative estimate, in the bounded case $C_A X=AX-XA$, by differentiating the conjugation in Hilbert–Schmidt norm. Subtracting the midpoint of the spectral interval from $A$ leaves $C_A$ unchanged, so $\|C_A\|\le D$. Thus $\|K_A^{-1}\|\le1+D^2/\lambda^2$, and likewise for $B$. The inverse difference identity gives

$$\|C_A^2-C_B^2\|\le\lambda^2(1+D^2/\lambda^2)^2\epsilon=:E.$$

Consequently each $Q$ changes by at most $E$, by unit Hilbert–Schmidt norm of $X_{xy}$. Every squared mean distance changes by at most $2E$, so all ordinary distances change by at most $e=\sqrt{2E}$, using $|\sqrt u-\sqrt v|\le\sqrt{|u-v|}$ for nonnegative $u,v$.

Here is the alignment step, which is necessary because each individual distance has lost its sign. Write $a_x=m_A(x)$ and $b_x=m_B(x)$. For $\delta>0$ choose labels $0,1$ whose $a$-values are within $\delta$ of their infimum and supremum, ordered so $a_0\le a_1$ (if the range is a singleton use the same label). Reflect all the $b$-values together if needed to have $b_1\ge b_0$. Translate to align label $0$. For $b_x\ge b_0$ the distance comparison to label $0$ gives $|(b_x-b_0)-(a_x-a_0)|\le e+2\delta$, since $a_x\ge a_0-\delta$. For $b_x<b_0$ subtract the distance from label $0$ to $1$ from the distance from $x$ to $1$:

$$ b_0-b_x\le |a_1-a_x|-(a_1-a_0)+2e\le a_0-a_x+2\delta+2e.$$

The left side is positive and $a_x-a_0\ge-\delta$, so the aligned error has absolute value at most $2\delta+2e$. These inequalities are uniform in $x$ with **one** sign and shift. The supremum of the absolute quadratic form of a bounded self-adjoint operator on unit vectors equals its norm by the spectral theorem. Taking the infimum over shifts and signs and then $\delta\downarrow0$ proves the stated bound.

For sharpness take $A=0$ and $B=\operatorname{diag}(-h/2,h/2)$ with $0<h\le D$. The best error after shifting or negating is $h/2$. Both channels fix diagonal matrices, while on the two off-diagonal matrix units their multipliers are respectively $1$ and $\lambda^2/(\lambda^2+h^2)$. Thus $\epsilon=h^2/(\lambda^2+h^2)$ exactly. Any bound with exponent exceeding $1/2$ and fixed $D,\lambda$ would be $o(h)$ as $h\downarrow0$, which is impossible.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=76), AMS Graduate Studies in Mathematics 157 (2014), §2.1, (2.5)–(2.6), printed p. 64, for pure-state expectation and variance; §2.2, (2.16)–(2.17), printed p. 67, for quadratic forms and polarization; §3.1, (3.26) and Theorem 3.2, printed pp. 103–104, for the spectral multiplier domain and integrals; §5.1, Theorems 5.1(i) and 5.3, printed pp. 145–148, for the unitary group of a self-adjoint operator and the converse generator theorem. The random-time measurements, inverse-form reconstruction, ambiguity and quantitative stability and sharpness assertions are deductions here.
