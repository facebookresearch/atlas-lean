# Jacobi chains from two endpoint probability records

On a labeled path with sites $1,\ldots,n$ ($n\ge2$), or on the half-line of positive integers, let $J$ be a real Jacobi Hamiltonian:

$$Je_j=a_{j-1}e_{j-1}+b_j e_j+a_j e_{j+1},\qquad a_j>0,\quad b_j\in\mathbb R,$$

omitting absent neighbors. The coefficients are bounded in the half-line case. The positivity of the bonds fixes the signs of the basis vectors relative to one another. Only site $1$ is read out. In two experiments prepare $e_1$ and $(e_1+e_2)/\sqrt2$, respectively, and observe

$$p(t)=|\langle e_1,e^{-itJ}e_1\rangle|^2,\qquad s(t)=\tfrac12|\langle e_1,e^{-itJ}(e_1+e_2)\rangle|^2.$$

The second preparation is a **coherent superposition**, not a random choice of initial site. Exact records on any nonempty open time interval determine all $a_j$ and $b_j-b_1$, including the length if finite. Conversely adding one real scalar to every $b_j$ is invisible. For a known $n$-site chain, just the derivatives at zero of both records through order $2n-2$ suffice, and that order is sharp for every $n\ge2$.

More generally replace the second preparation by $\alpha e_1+\beta e^{i\phi}e_2$ with known $\alpha,\beta\ge0$, $\alpha^2+\beta^2=1$ (a common phase is irrelevant). If $\beta>0$, the two records determine the centered chain uniquely for all inputs exactly when $\alpha\cos\phi\ne0$. When $\alpha\cos\phi=0$ the only centered possibilities are the given chain and its reflection in energy: the same positive bonds and the opposite centered diagonals. They coincide when all the centered diagonals vanish. This is not a spatial reversal of the site order. If $\beta=0$ the second reading simply repeats the survival probability; that probability alone need not identify the chain.

## Depends on

- [Changing the generator of a cyclic spectral model](../../operator-theory/spectral-theory/spectral-theorem-for-bounded-self-adjoint-operat/changing-the-cyclic-generator.md): the scalar spectral law of the endpoint is $\mu(B)=\langle e_1,E_J(B)e_1\rangle$. The endpoint is cyclic: $J^k e_1$ has no component past $k+1$, and its component at $k+1$ is $a_1\cdots a_k>0$ whenever that site exists. Thus these vectors successively span each finite initial segment. On the half-line the diagonal part and the two weighted shifts are bounded; the shifts are adjoints of each other and the diagonal is real, so the operator is self-adjoint. Inner products here are linear in the second entry.
- [The unitary exponential of a self-adjoint operator](../../operator-theory/spectral-theory/partial-hilbert-operators/unitary-evolution-and-product-formulas/unitary-exponential-and-its-domain.md): both records are defined through $e^{-itJ}$; $\ell^2$ of the sites is separable, so the page applies to the self-adjoint $J$.

## Proof depends on

- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../operator-theory/spectral-theory/spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md): multiplying the evolution by $e^{itb_1}$ changes neither record. In the rest of the proof write $J$ for $J-b_1 I$, so $b_1=0$, and put $a=a_1$, $u(t)=\langle e_1,e^{-itJ}e_1\rangle$, $v(t)=\langle e_1,e^{-itJ}e_2\rangle$. The bounded-operator exponential power series is entire in $t$. The measured probabilities are real analytic (each product $g(t)\overline{g(t)}$ on the real line extends as $g(z)\overline{g(\bar z)}$). Hence interval data fix their germs at zero. Since $Je_1=a e_2$ and $J$ commutes with its exponential, $iu'=av$. In particular $u(0)=1$, $u'(0)=0$, $u''(0)=-a^2$, and $a=\sqrt{-p''(0)/2}$.

**Recovering the lost phase.** Write $j(t)=\operatorname{Im}(\bar u(t)u'(t))$. For the equal real superposition the measured functions obey

$$(ap-j)^2=2a^2ps-(p'/2)^2.$$

Indeed $a\bar u(u+v)=ap+i\bar u u'=ap-j+i p'/2$. The square root on the left is not chosen by taking the absolute value at every time. It is the real analytic root with value $a>0$ at zero, so the data uniquely give $j$ near zero. Since $p(0)=1$ one can reconstruct the centered endpoint amplitude there by

$$u(t)=\sqrt{p(t)}\exp\!\left(i\int_0^t\frac{j(\tau)}{p(\tau)}\,d\tau\right).$$

Its germ determines its entire power series and therefore its values at every real time. In particular a later zero of $u$ never requires division by zero or an independent choice of a phase on the other side. No stability of this analytic continuation from distant time data is asserted.

For the general second preparation denote its probability by $s_\phi$ and put $c=a\alpha/\beta$ for $\beta>0$. Multiplying the complex output amplitude by $(a/\beta)e^{-i\phi}\bar u$ and separating real and imaginary parts gives

$$(cp\cos\phi-j)^2=(a/\beta)^2p s_\phi-(p'/2-cp\sin\phi)^2.$$

If $c\cos\phi\ne0$, the left root has specified nonzero value $c\cos\phi$ at zero, again fixing the germ. If $c\cos\phi=0$, the data instead fix $j^2$. Two real analytic currents with this square must agree or be negatives as germs, since the product of their difference and sum vanishes identically. Thus the candidate amplitudes are $u$ and $\bar u$ on the real axis; when $j\equiv0$ these are the same. To see both possibilities are genuine, take $D e_j=(-1)^{j-1}e_j$ and $\widetilde J=-DJD$. This keeps each bond positive, negates every centered diagonal, and takes $(u,v)$ to $(\bar u,-\bar v)$ because the matrix of $J$ is real. When $\alpha=0$ or $\cos\phi=0$, the second probability is unchanged, as is $p$. The same example shows the obstruction for $\beta=0$, without asserting this exhausts survival-only ambiguities. The coefficient recovery below rules out any further partners when $\beta>0$.
- [Compactly supported measures are determined by their moments](../integral-transforms/moment-problem-for-compactly-supported-measures/ext-of-forall-integral-pow-eq-of-compl-i.md): the scalar functional calculus gives $u(t)=\int e^{-itx}\,d\mu(x)$ for the centered chain. All moments $m_k=\langle e_1,J^k e_1\rangle=i^k u^{(k)}(0)$ are therefore recovered. The law has compact support since $J$ is bounded; equality of all moments determines it (for two candidates use a compact interval containing both supports). More directly, the entries in the labeled site basis are recoverable from the moment Gram form. Orthonormalize $1,x,x^2,\ldots$ with positive leading coefficients for the scalar product $\int\overline fg\,d\mu$ until a residual has zero norm. The resulting polynomials $P_k$ satisfy $P_k(J)e_1=e_{k+1}$: the preceding powers span precisely the preceding sites, and the new leading component has positive sign by the bond product. A zero residual occurs exactly at the first absent site. The coefficients are then

$$b_j=\int xP_{j-1}^2\,d\mu,\qquad a_j=\int xP_{j-1}P_j\,d\mu$$

for the sites and bonds present. In particular identical amplitudes fix the centered chain including possible termination. Complex conjugation of the amplitude replaces the centered spectral variable by its negative, consistently with the actual reflected chain above.

**Exact finite jet order.** For the equal real preparations let $N=2n-2$. Knowing $p,s$ through degree $N$ supplies the same number of coefficients of $(ap-j)^2$: the apparent missing derivative in $(p')^2$ is multiplied by $p'(0)=0$. The constant term of the root is $a$, so comparison of coefficients of its square recursively determines each of its coefficients through degree $N$ by division by $2a$. Recover $j/p$ through that degree using $p(0)=1$; integration gives the phase through degree $N+1$. On real times $u(-t)=\bar u(t)$ by self-adjointness, so $p$ is even. Since $N$ is even, its degree-$N+1$ coefficient is zero without further measurement; hence the positive germ $\sqrt p$ is known through $N+1$ as well. The formula for $u$ yields $m_0,\ldots,m_{2n-1}$. The Gram products constructing $P_0,\ldots,P_{n-1}$ use degrees at most $2n-2$; the last diagonal needs degree $2n-1$. This proves sufficiency without requiring a prior bound on entries.

For necessity, fix all entries except the last diagonal and change that diagonal by a nonzero $d$. In the expansion of $m_k$ as a sum over length-$k$ walks from $1$ back to $1$, dependence on $b_n$ requires traveling to $n$, taking a diagonal step there and traveling back. No such walk has length below $2n-1$. At length $2n-1$ the walk is unique, giving moment difference $d\prod_{j=1}^{n-1}a_j^2\ne0$. Thus the two $u$ agree through degree $2n-2$ and the corresponding $v=iu'/a$ through degree $2n-3$. Both probability records have the same jets through $2n-3$. At degree $2n-2$ the first new coefficient of $v$ is real and nonzero (it is proportional to $i(-i)^{2n-1}$); it contributes without cancellation to the interference with $u(0)=1$ in $s$. The centered chains are different, proving sharpness also for $n=2$.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=88), AMS Graduate Studies in Mathematics 157 (2014), §2.2: proving bounded self-adjointness for the **two-sided** Jacobi rule with bounded real coefficients is posed as an exercise in Problem 2.1, printed p. 76. Section 3.1, (3.17), printed p. 102, gives the scalar spectral integral (with its bounded Borel extension there); §5.1, Theorem 5.1(i)–(ii), printed pp. 145–146, gives the forward unitary evolution and its derivative on the generator domain. The finite and half-line endpoint experiments, phase and coefficient recovery, reflection classification and sharp finite jet order are deductions here.
