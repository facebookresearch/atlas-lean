# Flux and heat storage in a two-material rod

A rod of length $L>0$ and unit cross-section has both ends held at temperature zero and generates one unit of heat per unit length per unit time. Its thermal **resistivity** (the reciprocal of conductivity) is $\rho(x)=\rho_0+\Delta\mathbf1_E(x)$, where $0<\rho_0<\rho_1$, $\Delta=\rho_1-\rho_0$ and the measurable high-resistance phase $E\subset[0,L]$ has prescribed length $0<s<L$. Write $h=L-s$ and $R=\rho_0 L+\Delta s$. The steady temperature satisfies

$$-(\rho^{-1}u')'=1,\qquad u(0)=u(L)=0.$$

Record the **outward** heat flux $m$ at the left end and the total integrated temperature $Q=\int_0^L u(x)\,dx$. With unit volumetric heat capacity, $Q$ is the stored heat relative to the boundary temperature. The right outward flux is $L-m$. Labels distinguish the two ends.

**Attainable pairs.** For proposed $m$ put

$$c=\frac{Rm-\rho_0L^2/2}{\Delta s},\qquad \bar c=\frac{L^2/2-sc}{h},\qquad V(m)=\frac{m^3+(L-m)^3}{3}.$$

The pair $(m,Q)$ occurs if and only if $s/2\le c\le L-s/2$ and $Q_-\le Q\le Q_+$, where

$$Q_-=\rho_0 V(m)+\Delta\left[s(c-m)^2+\frac{s^3}{12}\right],\qquad Q_+=\rho_1 V(m)-\Delta\left[h(\bar c-m)^2+\frac{h^3}{12}\right].$$

Here $c$ and $\bar c$ are the respective phase centroids; neither is generally the midpoint of the rod. Write $I(z,k)=[z-k/2,z+k/2]$. At fixed flux the only minimizing design, up to null sets, is $E_-=I(c,s)$. The only maximizing design is $E_+=[0,L]\setminus I(\bar c,h)$. **Every intermediate pair** is realized with the high-resistance phase occupying at most two intervals. At either extreme admissible flux the two designs coincide and there is only one admissible $Q$.

The sharp deficit estimates at fixed flux are

$$ Q-Q_-\ \ge\ \frac{\Delta s}{8}|E\mathbin\triangle E_-|^2,\qquad Q_+-Q\ \ge\ \frac{\Delta h}{8}|E\mathbin\triangle E_+|^2,$$

where $|\cdot|$ denotes length and $\triangle$ is symmetric difference. At every strictly interior admissible flux, the constants in both bounds are attained by nontrivial, arbitrarily small exchanges of material (separate designs for the two bounds).

## Depends on

- [Weak solution of a divergence-form elliptic equation](../../../partial-differential-equations/weak-solutions-of-elliptic-equations/is-weak-solution-on.md): the forcing is uniform, and the weak Dirichlet equation is $\int_0^L\rho^{-1}u'\varphi'\,dx=\int_0^L\varphi\,dx$. No derivative of the material coefficient or finite-interface assumption is made.
- [Elements of H¹₀(0, 1) as primitives of square-integrable derivatives](../../../partial-differential-equations/weak-solutions-of-elliptic-equations/weak-h10.md): rescale the unit interval to $(0,L)$. An $H^1$ function has a representative equal to a constant plus the integral of its weak derivative, and it belongs to $H^1_0$ exactly when both endpoint values vanish. This applies to the temperature and tests, and the $H^1$ characterization applies to the flux once its distributional derivative is known. The boundary temperatures are prescribed, not the flux.

## Proof depends on

- [Fundamental theorem of calculus for absolutely continuous functions](../../../../MeasureTheory/real-functions/absolutely-continuous-functions/fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md): the weak equation gives $(\rho^{-1}u')'=-1$ in distributions. Hence $\rho^{-1}u'=m-x$ almost everywhere for some scalar $m$ (a locally integrable function with zero distributional derivative is constant). Integrating $u'=\rho(m-x)$ from the left end constructs an absolutely continuous solution. Its right trace is zero exactly when $m=\int_0^L x\rho(x)dx/R$ because $R=\int_0^L\rho$. This formula proves existence and uniqueness: the constructed function is Lipschitz, has zero traces, and integration by parts against a zero-trace test verifies the weak equation. The physical flux in the positive $x$ direction has the affine representative $-\rho^{-1}u'=x-m$. Its two outward traces are $m,L-m$, even if $E$ oscillates all the way to an endpoint. In particular $0<m<L$, and the temperature increases up to $x=m$ and decreases thereafter. Testing by $u$ gives

$$Q=\int_0^L \rho^{-1}|u'|^2dx=\int_0^L(x-m)^2\rho(x)dx.$$

Thus flux fixes a first moment and heat storage is a weighted central second moment. Writing out the first moment gives $\int_E x\,dx=sc$, and subtraction gives $\int_{E^c}x\,dx=h\bar c$ with complement in the rod. Among sets of length $s$, $\int_E x\,dx$ is least on $[0,s]$ and greatest on $[L-s,L]$: replacing mass to the left of $s$ by equal mass to its right strictly increases the integral, unless nothing changes up to null sets; reflect for the maximum. This proves the necessary range of $c$ and uniqueness at its endpoints. Every $c$ in that range is realized by $I(c,s)$. Equivalently, the flux values form the closed interval obtained by substituting its two endpoints in $m=(\rho_0 L^2/2+\Delta sc)/R$. The corresponding $\bar c$ is in $[h/2,L-h/2]$.
- [Oriented integral balance law](has-deriv-at-integral-of-local-conservat.md): the interval balance underlying the affine flux is consistent with the unit source: the change of the rightward flux from $a$ to $b$ is $b-a$ for $0\le a\le b\le L$. No smoothness of $\rho$ is needed for this identity because the flux itself is affine. To compare designs at fixed $m$, split the weighted moment as $\rho_0 V(m)+\Delta\int_E(x-m)^2dx$, where $V(m)=\int_0^L(x-m)^2dx$. The last integral is $s(c-m)^2+\int_E(x-c)^2dx$ since $\int_E(x-c)dx=0$. Alternatively split it as $Q=\rho_1 V(m)-\Delta\int_{E^c}(x-m)^2dx$, with the analogous decomposition around $\bar c$.

Here is the sharp comparison needed in both splittings. For a set $B$ of length $k>0$ with centroid $z$, compare it to $I=I(z,k)$. Work on the whole real line, extending the indicator of $B$ by zero outside the rod. Set $t=|B\setminus I|=|I\setminus B|=|B\triangle I|/2$. Of length $t$ outside $I$, the smallest possible integral of $(x-z)^2$ is on the two adjacent outer layers $k/2<|x-z|<(k+t)/2$. This follows by subtracting the common threshold $((k+t)/2)^2$ on the difference of the two equal-length sets: any mass farther out has at least the threshold value and any mass omitted inside has at most that value. Among removed sets of length $t$ inside $I$, the largest integral is on the inner layers $(k-t)/2<|x-z|<k/2$, by the same comparison with the inner threshold. Therefore

$$\int_B(x-z)^2dx-\frac{k^3}{12}\ \ge\ 2\int_{k/2}^{(k+t)/2}r^2dr-2\int_{(k-t)/2}^{k/2}r^2dr=\frac{kt^2}{2}.$$

This comparison remains valid when the rod wall prevents one of the outer layers from fitting, since allowing points off the rod could only reduce the infimum used in the lower bound. Substitute $B=E$ and $B=E^c$, respectively. The interval designs do fit the rod by the centroid ranges, giving both extremal values and the stated deficit inequalities. Zero deficit at either extremum forces zero symmetric difference. At interior flux, both intervals used as comparison sets lie strictly inside the rod. For each one, remove the two inner boundary layers of width $t/2$ and add the two adjacent outer layers of width $t/2$, taking $t>0$ small. Both length and centroid are unchanged by symmetry, so the flux is fixed and the preceding inequality is equality. For the upper bound perform this exchange on the *low*-resistance phase and then take its complement. At extreme flux no nontrivial exchange is possible.
- [Intermediate value theorem](../../../real-functions/continuity-and-functional-equations/intermediate-value-theorem.md): for an explicit realization at a prescribed flux, put $\theta=(c-s/2)/h\in[0,1]$ and $\ell=s(1-\theta)$. Open a gap of length $g$ anywhere from $0$ to $h$ using the two intervals

$$a=c-s/2-\theta g,\qquad E_g=[a,a+\ell]\ \cup\ [a+\ell+g,a+s+g].$$

Empty-length pieces may be discarded. Since $a=\theta(h-g)\ge0$ and $a+s+g=s+\theta h+(1-\theta)g\le L$, the set stays in the rod. Its points can be parametrized, apart from endpoints, by $a+y+g\mathbf1_{y>\ell}$ for $0\le y\le s$ with length measure $dy$; hence its length is $s$ and its centroid is $a+s/2+g(s-\ell)/s=c$. At $g=0$ it is $E_-$; at $g=h$ the complementary interval has length $h$ and centroid $\bar c$, so it is $E_+$. In fact at fixed flux

$$Q(E_g)-Q_-=\Delta\,\ell(s-\ell)\big(g+g^2/s\big).$$

To see this, center the parametrization at $c$ and expand the square. The linear term in $g$ uses $2\int_\ell^s(y-s/2)dy=\ell(s-\ell)$, and the squared centered indicator has integral $\ell(s-\ell)/s$. This is continuous from the lower to the upper value, strictly increasing at interior flux, proving full attainability. If one allows a phase to be absent or the two resistivities equal, the material coefficient is constant, say $\rho$; then $m=L/2$ and $Q=\rho L^3/12$. For equal resistivities no placement of phase labels can be distinguished.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=28), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §1.4.2, Example 1.4.5, (1.4.10)–(1.4.11), printed pp. 18–19, for the conductive flux proportional to the negative temperature gradient and the source-free heat balance. Unit internal heating, the measurable two-material Dirichlet problem, the attainable region and its sharp design bounds are deductions here.
