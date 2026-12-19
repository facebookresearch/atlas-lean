# Recovering a generator from quadratic survival loss

Let $A$ be a possibly unbounded self-adjoint operator on a nonzero complex Hilbert space $H$, and let $U_A(t)=e^{-itA}$. For each unit vector $v$, observe the loss of squared return amplitude near time zero. The extended limit

$$
 L_A(v)=\lim_{t\to0,\ t\ne0}\frac{1-|\langle v,U_A(t)v\rangle|^2}{t^2}
$$

exists in $[0,\infty]$. It is finite exactly when $v\in D(A)$; there it equals $\|Av\|^2-\langle v,Av\rangle^2$. Outside $D(A)$ the limit is $+\infty$, even when the spectral first moment is undefined. In particular any one sequence of nonzero real measurement times tending to zero suffices for these conclusions. No second operator derivative or membership in $D(A^2)$ is required.

For two self-adjoint operators $A,B$ on the same space, the following are equivalent:

- $L_A(v)=L_B(v)$ for **every** unit vector, with infinity included as a value.
- Their domains agree, and on that domain $B=\sigma A+cI$ for one sign $\sigma\in\{-1,1\}$ and one scalar $c\in\mathbb R$, independent of the state.

Thus state-by-state losses determine the domain and the generator up to exactly time reversal and an additive scalar. The ambiguities really persist even for all-time measurements of the squared return amplitudes. The data here are indexed by the vectors themselves, not given as a set of possible loss values or only as a supremum over states.

## Depends on

- [Infinitesimal generator of a one-parameter unitary group](../../../operator-theory/spectral-theory/partial-hilbert-operators/unitary-evolution-and-product-formulas/generator-of-a-one-parameter-unitary-group.md): use the self-adjoint generator convention $U_A(t)=e^{-itA}$, with the inner product linear in the second variable. The return amplitude is defined for every vector, not only vectors where the group has a strong derivative. The assertion also covers nonseparable spaces: only individual finite spectral measures of vectors and finite-dimensional subspaces of the domain are used.

## Proof depends on

- [Spectral integration against a projection-valued measure](../../../operator-theory/spectral-theory/spectral-integration-against-a-pvm.md): let $\mu$ be the spectral probability of $v$ for $A$. The return amplitude is $\int e^{-itx}d\mu(x)$, and the domain condition is $\int x^2d\mu(x)<\infty$, with this integral equal to $\|Av\|^2$ there. If it is finite, Cauchy–Schwarz also gives a finite first absolute moment and $\langle v,Av\rangle=\int x\,d\mu(x)$. No first moment will be taken until finiteness is known.
- [Fubini's theorem for iterated integrals](../../../../MeasureTheory/integration/iterated-integrals/integral-integral-swap.md): multiply the character integral by its conjugate, using boundedness and Fubini on two copies of $\mu$. The imaginary part cancels upon swapping coordinates. Thus for $t\ne0$ the observed ratio is the integral of the nonnegative kernel $(1-\cos(t(x-y)))/t^2$ against $\mu\otimes\mu$. It tends pointwise to $(x-y)^2/2$, which also bounds it from above because $1-\cos u\le u^2/2$.
- [Dominated convergence theorem along a countably generated filter](../../../../MeasureTheory/integration/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): with finite second moment the majorant is integrable by $(x-y)^2\le2x^2+2y^2$. The limiting integral is $\int x^2 d\mu-(\int x d\mu)^2$ after expanding the square and using independence of the two integration variables. This is the asserted variance on $D(A)$.
- [Fatou's lemma](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/fatou-s-lemma/fatou-lemma.md): if the second moment is infinite, choose $R>0$ for which $\mu([-R,R])>0$. On $|y|\le R$, $|x|>2R$, one has $(x-y)^2\ge x^2/4$. The integral of $(x-y)^2$ over the product is therefore infinite, without subtracting any infinite moments. Fatou’s lemma along **any** nonzero sequence tending to zero now gives infinite liminf for the measured ratios, proving the full extended limit. Consequently equality of the complete profiles gives a common domain $D$: it consists of zero and all nonzero vectors whose normalized losses are finite.
- [Cauchy–Schwarz inequality in an inner product space](../../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md): on $D$, set $C=A-B$ and $E=A+B$, both symmetric on that linear domain. Homogeneity of the variance formula gives the quartic identity for every $u\in D$,

$$
 \|u\|^2(\|Au\|^2-\|Bu\|^2)=\langle u,Cu\rangle\langle u,Eu\rangle.
$$

To polarize it, take $x,y\in D$ with $x\perp y$ and put $u=x+e^{i\theta}y$. On the left $\|u\|^2$ is constant, while each squared image norm involves only Fourier degrees $0,1,-1$. On the right the coefficient at frequency $2$ is $\langle x,Cy\rangle\langle x,Ey\rangle$. It must vanish, by integration against $e^{-2i\theta}$. Fix $y\ne0$. On $D\cap y^\perp$ either the form $x\mapsto\langle x,Cy\rangle$ vanishes identically or the form with $Ey$ does: otherwise one can choose witnesses for both and take a real linear combination avoiding the at most two scalar zeros of these affine forms. More explicitly, on the line through the two witnesses neither affine restriction is identically zero. The space $D\cap y^\perp$ is dense in $y^\perp$, since projection away from $y\in D$ preserves $D$, which is dense. Cauchy–Schwarz gives continuity of the two forms in $x$. Hence **each** $y\in D$ has $Cy\in\mathbb C y$ or $Ey\in\mathbb C y$.

The alternative cannot vary in a way that leaves both operators nonscalar. A linear map $S:D\to H$ preserving every vector’s span is scalar: compare its values on two independent vectors and their sum; when $\dim D=1$ this is immediate. If neither $C$ nor $E$ were scalar, there would be $x,z\in D$ with $(x,Cx)$ independent and $(z,Ez)$ independent. Choose linear functionals $f,g$ on $H$ making $f(x)g(Cx)-g(x)f(Cx)\ne0$, for instance the two coordinate functionals of this pair after projecting onto its span. Choose another pair $h,k$ with the corresponding determinant nonzero at $(z,Ez)$. For $y=x+t z$ the first determinant for $(y,Cy)$ is a polynomial of degree at most two with nonzero constant term. The second determinant for $(y,Ey)$ is a polynomial of degree at most two with nonzero quadratic coefficient. Pick real $t$ outside their finite sets of roots. This $y$ satisfies neither proportionality, contradicting the pointwise alternative. Thus $C$ or $E$ is scalar on **all** of $D$, not just on each finite-dimensional subspace. Its scalar is real by symmetry. This proves the claimed signed-shift relation, including the scalar and one-dimensional cases.

Conversely if $B=\sigma A+cI$ with common domain, $U_B(t)=e^{-itc}U_A(\sigma t)$ by spectral calculus. The phase disappears in the modulus; replacing $t$ by $-t$ conjugates the return amplitude by unitarity. The squared amplitudes agree for every state and every real time, so their extended quadratic loss profiles agree as well.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=116), 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), §3.1, (3.26), printed p. 103, and Theorem 3.2, (3.29)–(3.30), printed p. 104, for the square-integrability domain and scalar spectral formulas; §5.1, Theorem 5.1(i), printed pp. 145–146, for the strongly continuous unitary group. The finite-measure norm comparison used here with exponents $1$ and $2$ is posed as an exercise in Problem 0.36, printed p. 37. The extended quadratic return-loss identity, its infinite case and the resulting identification of the domain and generator up to a signed scalar shift are deductions here.
