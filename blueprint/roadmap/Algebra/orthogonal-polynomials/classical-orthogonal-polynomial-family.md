# Classical orthogonal polynomial family

A classical orthogonal polynomial family consists
of real polynomials $P_0, P_1, P_2, \dots$, each $P_n$ monic of degree exactly $n$, a measure
$\mu$ on $\mathbb{R}$, a measurable set $D \subseteq \mathbb{R}$ that is an interval with
nonempty interior, and a function $w : \mathbb{R} \to \mathbb{R}$ (the weight), such that
$w(x) \ge 0$ for every $x \in D$; $\mu$ is the measure with density $w$ with respect to
Lebesgue measure restricted to $D$; $\int P_m P_n \, d\mu = 0$ whenever $m \ne n$;
$\int P_n^2 \, d\mu \ne 0$ for every $n$; and there are real numbers $u_0, u_1, v_0, v_1, v_2$,
with $v_0, v_1, v_2$ not all zero, such that at every interior point $x$ of $D$ the weight is
differentiable and $(v_0 + v_1 x + v_2 x^2) \, w'(x) = (u_0 + u_1 x) \, w(x)$ (the Pearson
equation).

## Notes

**Worked example: the Green operator for the Laguerre weight.** On the half-line take $w(t)=e^{-t}$. The useful Pearson identity here is $(tw)'=(1-t)w$. Use the orthonormal rather than the monic convention: write

$$
L_n(t)=\sum_{k=0}^n(-1)^k\binom nk\frac{t^k}{k!}.
$$

Here $L_0=1$ and $L_1=1-t$. Their leading coefficient is $(-1)^n/n!$, so the monic family in the definition above is $P_n=(-1)^n n!L_n$. We use $L_n$ to keep the Hilbert-space normalisation. The coefficient formula gives $tL_n''+(1-t)L_n'+nL_n=0$: at degree $k$ the two terms to cancel are $(k+1)^2[t^{k+1}]L_n$ and $(n-k)[t^k]L_n$.

The polynomial basis is an input to the operator calculation, not a new basis claim (see [the Laguerre roadmap](https://github.com/TauCetiProject/TauCetiRoadmap/blob/8cc2f79f60ebc394160c214a3d0abd16c3c0aff9/TauCetiRoadmap/LaguerreJacobi/README.md)). For this weight the normalisation and totality can be checked directly. Leibniz's rule gives $wL_n=(t^nw)^{(n)}/n!$. Integrating $n$ times by parts against a real polynomial $q$ gives

$$
\int_0^\infty q L_n w\,dt=\frac{(-1)^n}{n!}\int_0^\infty q^{(n)}t^nw\,dt.
$$

There are no boundary terms: $t^nw$ vanishes to order $n$ at zero and its derivatives decay at infinity. The integral is zero for $\deg q<n$ and is one for $q=L_n$, since $\int_0^\infty t^n e^{-t}\,dt=n!$. To check completeness in $H=L^2([0,\infty),w\,dt;\mathbb C)$, let $h$ be orthogonal to every $L_n$, hence to every monomial. Then $F(z)=\int_0^\infty h(t)e^{zt}w(t)\,dt$ is holomorphic on $\operatorname{Re}z<1/2$: Cauchy–Schwarz bounds each differentiated integrand in $L^1$ locally there. All derivatives at zero vanish, so $F$ vanishes throughout this half-plane. For $m=0,1,\ldots$, substituting $s=e^{-t}$ in $F(-m)=0$ gives $\int_0^1 h(-\log s)s^m\,ds=0$. The transformed function lies in $L^2(0,1)$. [Polynomial density on a compact interval](../../Analysis/hilbert-spaces/orthogonal-polynomial-hilbert-basis.md), by affine rescaling and taking real and imaginary parts, makes it zero. The substitution thus proves the half-line completeness that compact-interval density alone does not give.

Equip the energy space $E$ with $a(u,v)=\langle u,v\rangle_H+\int_0^\infty u'\overline{v'}\,tw\,dt$, using the convention linear in the first entry. Here $u\in H$ and its weighted weak derivative $u'\in L^2(tw\,dt)$ is defined by

$$
\int_0^\infty u'\overline\phi\,tw\,dt=\int_0^\infty u\,\overline{-t\phi'-(1-t)\phi}\,w\,dt
\qquad(\phi\in C_c^\infty([0,\infty))).
$$

Tests are allowed to be nonzero at zero; the flux factor $tw$ vanishes there. The derivative is unique by density of interior tests in $L^2(tw\,dt)$; the test identities are closed under convergence in the two $L^2$ norms, so $E$ is Hilbert. Since $\|v\|_H\le\sqrt{a(v,v)}$, [Hilbert-space Riesz representation](../../Analysis/hilbert-spaces/riesz-representation-hilbert.md) gives one $Gf\in E$ satisfying $a(Gf,v)=\langle f,v\rangle_H$ for all $v\in E$. Viewed in $H$, $G$ is a contraction.

Each $L_n$ lies in $E$ by ordinary integration by parts. In the weak derivative identity for $v\in E$, use $\phi=\chi_R L_n'$, where $\chi_R$ equals one on $[0,R]$, vanishes beyond $2R$, and $|\chi_R'|\le C/R$. Exponential decay makes $\chi_R L_n'\to L_n'$ in $L^2(tw\,dt)$ and $t\chi_R'L_n'\to0$ in $H$. Passing to the limit and using the differential equation gives $a(v,L_n)=(n+1)\langle v,L_n\rangle_H$. By conjugate symmetry and uniqueness, the Green operator therefore acts by

$$
G L_n=\frac{1}{n+1}L_n.
$$

The shift by one is the $\langle u,v\rangle_H$ term in the energy; the positive differential expression is $-tu''-(1-t)u'+u$. The [compact diagonal criterion](../../Analysis/operator-theory/integral-and-multiplication/diagonal-operators/is-compact-operator-diagonal-clm-iff.md) now gives compactness, and the [diagonal spectrum formula](../../Analysis/operator-theory/integral-and-multiplication/diagonal-operators/spectrum-diagonal-clm.md) adds exactly one point to the simple eigenvalues $1/(n+1)$: zero. The range contains every polynomial but is not all of $H$: the vector with coefficients $1/(n+1)$ would require a preimage with constant coefficients one. Thus zero is in the continuous spectrum, not the point or residual spectrum. The inverse $A=G^{-1}$ on $\operatorname{ran}G$ has eigenvalues $n+1$, not $1/(n+1)$: in these coordinates its domain is $\sum_n(n+1)^2|u_n|^2<\infty$.

## Sources for the Laguerre example

- Frédéric Paulin, [*Compléments de théorie spectrale et d’analyse harmonique*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_magistere2.pdf#page=159), 2018–2019, E.68, pp. 159–160 (including the polynomial formula in note 24); correction pp. 219–221 through (5a). The question poses (5b); the printed correction proceeds directly from (5a) to E.69. The variational identification and the resulting full spectrum are justified here.
- Daniel Leonforte, [*Generalised Laguerre polynomials*](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/PhyslibAlpha/Mathematics/SpecialFunctions/Laguerre.lean), `PhyslibAlpha.laguerre`, `laguerre_ode` and `integral_laguerre_sq_alpha` at parameter zero: the polynomial, its equation and its squared norm, respectively.
- [ATLAS #4501](https://github.com/facebookresearch/atlas-lean/issues/4501) and its [pinned Laguerre–Jacobi roadmap](https://github.com/TauCetiProject/TauCetiRoadmap/blob/8cc2f79f60ebc394160c214a3d0abd16c3c0aff9/TauCetiRoadmap/LaguerreJacobi/README.md), §§1–2: the polynomial formula, norm and weighted basis; the roadmap excludes the Sturm–Liouville spectral problem. [ATLAS #4674](https://github.com/facebookresearch/atlas-lean/issues/4674) and the [completed weighted-basis roadmap](https://github.com/TauCetiProject/TauCetiRoadmap/blob/8cc2f79f60ebc394160c214a3d0abd16c3c0aff9/Completed/OrthogonalL2Bases/README.md) cover the general basis method; see the [exponential-moment completeness theorem](https://github.com/TauCetiProject/TauCeti/blob/2fd255d997f47c0b5d834ee416c7015d55444ce5/TauCeti/Analysis/InnerProductSpace/PolynomialCompleteness.lean). Neither filing identifies the Green operator of this form.
