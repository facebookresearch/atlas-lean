# Why the exterior derivative is forced by its action on functions

In a chart one writes $d(a\,dx^i)=da\wedge dx^i$. But the coordinate $x^i$ need not be a function on the whole manifold. Why should a rule given only on **global** forms obey this calculation? First prove that its value at a point depends only on the form near that point. Locality is a conclusion, not one of the rules.

Let $M$ be a finite-dimensional Hausdorff, second-countable smooth real manifold without boundary. A smooth $p$-form is a smooth section of $\Lambda^p T^*M$: its value at $x$ is an alternating $p$-linear map on $T_xM$. Smoothness concerns the variation of those maps, not alternation at a single point. The wedge is taken pointwise. Write $\Omega^0(M)=C^\infty(M,\mathbb R)$ and $\Omega^p(M)=0$ for $p>\dim M$.

There is exactly one real-linear operator $D$ of degree $+1$ on these forms satisfying the following rules:

$$
Df=df,\qquad D(df)=0,\qquad
D(\alpha\wedge\beta)=D\alpha\wedge\beta+(-1)^p\alpha\wedge D\beta
\quad (\deg\alpha=p).
$$

Here $df_x(v)$ is the ordinary derivative of the function $f$ in the direction $v$. Only functions are tested in the second rule. The resulting operator, the exterior derivative $d$, has $d^2=0$ on **every** degree and commutes with pullback by every smooth map. No orientation is needed.

## Proof

**Force the operator into a chart.** If a global form $\gamma$ vanishes on an open neighbourhood $U$ of $x$, take a smooth function $\chi$ equal to one near $x$ and supported inside $U$. For instance, take a smaller closed coordinate ball about $x$ inside $U$ and a smooth partition on that ball subordinate to the single open set $U$. Then $\chi\gamma=0$. The product rule at $x$ gives

$$
0=d\chi_x\wedge\gamma_x+\chi(x)(D\gamma)_x=(D\gamma)_x.
$$

Subtract two inputs: agreement near $x$ implies agreement of their outputs at $x$. No continuity of $D$ as an operator has been assumed.

On a coordinate neighbourhood with coordinates $u^1,\ldots,u^n$, write $\omega=\sum_I a_I\,du^I$, where $I$ is strictly increasing and $du^I$ is the wedge in that order. The coefficients are smooth: evaluate the section on the corresponding coordinate frame. Take $\chi$ supported compactly in this chart and equal to one near $x$. Extend $\chi a_I$ and $\chi u^j$ by zero to smooth global functions $A_I$ and $U^j$. The global form $\sum_I A_I\,dU^{i_1}\wedge\cdots\wedge dU^{i_p}$ agrees with $\omega$ near $x$. Applying $D$ to it differentiates only the coefficients, since $D(dU^j)=0$. Thus any candidate must satisfy

$$
(D\omega)_x=\sum_I (da_I)_x\wedge(du^I)_x.
$$

This proves uniqueness. It does not assume a global coframe, or assume that every local coefficient extends unchanged to the whole manifold.

**Construct the operator the calculation predicts.** On a Euclidean open set use the displayed coordinate formula to define $d$. On $a\,du^I\wedge b\,du^J$, the ordinary product rule differentiates $ab$; moving $db$ past the $p=|I|$ coordinate factors gives $(-1)^p$. This proves the graded rule by linearity (repeated factors give zero). On a function $a$ the second derivative contributes

$$
d(da)=\sum_{i,j}\partial_j\partial_i a\;du^j\wedge du^i=0:
$$

the mixed partials agree, the swapped wedges have opposite signs, and the diagonal terms vanish. This is a local use of symmetry; one may cut $a$ off about the evaluation point to apply the Euclidean result for global functions. Since the coordinate wedges themselves are closed, $d^2(a\,du^I)=0$ as well.

To glue the chart operators, take a smooth map $F$ of Euclidean open sets and target coordinates $v^j$. Pullback inserts $dF_x$ in **each** argument of the target covector. For $b\,dv^J$ it gives $(b\circ F)\,dF^{j_1}\wedge\cdots\wedge dF^{j_q}$. The derivative of each $dF^j$ is zero and $d(b\circ F)=F^*db$. Hence $d(F^*\eta)=F^*(d\eta)$. In particular the chart prescriptions agree under a change of coordinates, so define a smooth form globally. Applying the same calculation in charts of two manifolds proves naturality for an arbitrary smooth map, including restrictions to opens. The map need not have an inverse. This proves existence and all the asserted properties.

## A sign check with a singular pullback

On $\mathbb R^n$, $n\geq1$, put $\nu=dx^1\wedge\cdots\wedge dx^n$ and take the $(n-1)$-form $\sigma_x(v_1,\ldots,v_{n-1})=\nu(x,v_1,\ldots,v_{n-1})$. Expansion in the first slot gives an omitted-coordinate term with coefficient $(-1)^{i-1}x^i$. When $d$ differentiates this term, moving $dx^i$ back to position $i$ produces **the same sign**. Thus $d\sigma=n\nu$. For any linear endomorphism $A$,

$$
(A^*\sigma)_x(v_1,\ldots,v_{n-1})
=\nu(Ax,Av_1,\ldots,Av_{n-1})=(\det A)\,\sigma_x(v_1,\ldots,v_{n-1}).
$$

In particular a reflection gives a minus sign and a singular map gives zero. The determinant is signed, not absolute: this is an identity of forms, not a change of variables for a measure.

## Depends on

- [Smooth forms on the whole manifold](global-forms.md)

## Proof depends on

- [Coordinate representative of a tangent form](chart-form.md)
- [Smooth partitions of unity on closed sets](../../../Geometry/differential-topology/partition-of-unity-existence.md)
- [Symmetry of mixed partial derivatives](../../../Analysis/real-functions/multivariable-calculus/partial-derivatives-and-symmetry-of-mixed-partia/iterated-partial-deriv-commute.md)

## Sources

- Frédéric Paulin, [*Géométrie différentielle élémentaire*, ENS 2006–2007, §6.1, pp. 217–225](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/coursENS_geodiff.pdf#page=217). Propositions 6.1–6.4 give the wedge, pullback and local coordinates. Theorem 6.5, its remark about testing the square on functions, and Lemmas 6.6–6.7 supply the localisation and construction above. The proof here spells out the global extensions; it is not a formal proof credit for the chart operator.
- Paulin, same edition, [E.144, p. 279](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/coursENS_geodiff.pdf#page=279) and [its schème, pp. 293–294](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/coursENS_geodiff.pdf#page=293). The sign check uses the schème’s determinant argument rather than its cofactor calculation.
- [Tau Ceti differential geometry roadmap, layer 1](https://github.com/TauCetiProject/TauCetiRoadmap/blob/8cc2f79f60ebc394160c214a3d0abd16c3c0aff9/TauCetiRoadmap/DifferentialGeometry/README.md#L862-L888), for the surrounding chart calculus and pullback law. This is roadmap context, not the source of the global uniqueness proof.
