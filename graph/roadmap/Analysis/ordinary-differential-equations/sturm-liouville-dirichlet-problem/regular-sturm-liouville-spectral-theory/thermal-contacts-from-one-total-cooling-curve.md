# Thermal contacts from one total cooling curve

A homogeneous rod of known length $L>0$ and unit volumetric heat capacity has unknown diffusivity $\kappa>0$ and two unknown finite conductances $a,b\ge0$ to surroundings held at temperature zero. The model, including the sign and units of the conductances, is

$$u_t=\kappa u_{xx},\qquad \kappa u_x(0,t)=a u(0,t),\qquad -\kappa u_x(L,t)=b u(L,t).$$

Start with $u(\cdot,0)=1$ in $L^2(0,L)$ and use the heat semigroup with these separated boundary conditions. Compatibility at the initial corners is not required. Observe **only** the total heat $H(t)=\int_0^L u(x,t)\,dx$ for $t>0$, in known time units. Reversing the rod always preserves this record.

If both conductances are positive and unequal, the curve determines $\kappa$ and the unordered pair $\{a,b\}$ uniquely. The complete exceptions are as follows:

- If $H\equiv L$, both ends are insulated and every positive diffusivity works.
- The triple $(\kappa,\{h,0\})$ with $h>0$ and the triple $(\kappa/4,\{h/2,h/2\})$ have identical curves. These two triples, up to swapping ends, form the entire fiber of either record.

The first four coefficients of one large-frequency expansion already give the same identification among realizable curves. The first three are not sufficient even among pairs of positive unequal conductances. A test below distinguishes realization of a complete proposed curve from mere agreement at those four coefficients.

## Depends on

- [Regular Sturm–Liouville operator with separated boundary conditions](separated-boundary-operator.md): the spatial operator is $-\kappa\partial_x^2$ with the two separated Robin conditions, including a Neumann condition for a zero conductance. The coefficients in the boundary *derivative* conditions are $a/\kappa,b/\kappa$; confusing them with the conductances changes the inverse scaling. Integration by parts gives the nonnegative form $\kappa\int|v'|^2+a|v(0)|^2+b|v(L)|^2$.

## Proof depends on

- [Spectral theorem for regular Sturm–Liouville problems](eigenfunction-basis.md): write $A$ for the nonnegative Robin operator. The separated eigenfunction expansion gives $H(t)=\langle 1,e^{-tA}1\rangle$ as a sum of decaying exponentials with nonnegative weights summing to $L$. In particular the record is bounded continuous with limit $L$ at zero. Let $s>0$, and compute from it

$$ Z(s)=s\left(L-s\int_0^\infty e^{-st}H(t)\,dt\right).$$

Termwise Laplace integration in the eigenbasis shows that $s\int e^{-st}H(t)dt=\int_0^L v_s(x)dx$, where $v_s=s(s+A)^{-1}1$. Equivalently, $\kappa v_s''=s(v_s-1)$ with the same endpoint conditions: the unique classical solution of this inhomogeneous equation has exactly the resolvent coefficients by integration against each eigenfunction. Integrating the equation over the rod gives $Z(s)=a v_s(0)+b v_s(L)$.

**Exact response and its large-frequency coefficients.** Put $k=\sqrt{s/\kappa}$, $y=\sqrt{\kappa s}$ and $z=e^{-kL}$. In the form $v_s(x)=1-X e^{-kx}-Y e^{-k(L-x)}$, the two boundary conditions are

$$\begin{pmatrix}y+a&(a-y)z\\(b-y)z&y+b\end{pmatrix}\binom X Y=\binom a b.$$

The determinant is strictly positive because $|a-y|\le a+y$, $|b-y|\le b+y$ and $0<z<1$. Thus the full predicted response is $a(1-X-zY)+b(1-Y-zX)$. For large $s$, setting $z=0$ in this formula incurs only an exponentially small error: the inverse diagonal factors $(y+a)^{-1},(y+b)^{-1}$ leave a system with diagonal one and off-diagonal entries bounded by $z$, and its right side is bounded. Hence $Z(s)=ay/(y+a)+by/(y+b)+O(e^{-kL})$. Expanding the two geometric series gives, for every fixed $N\ge0$,

$$Z(s)=\sum_{j=0}^N (-1)^j m_j s^{-j/2}+O(s^{-(N+1)/2}),\qquad m_j=a(a/\sqrt\kappa)^j+b(b/\sqrt\kappa)^j.$$

At $j=0$ take $m_0=a+b$. The signed coefficients are recovered successively by subtracting lower powers and taking the scaled limit. They are moments of a positive measure with at most two atoms: each active contact of strength $h$ contributes weight $h$ at $h/\sqrt\kappa$; an insulated contact contributes nothing.

**Inverting the four coefficients.** If $m_0=0$ the only possible contacts are $a=b=0$, and the initial constant remains constant. For $m_0>0$ define $D=m_0m_2-m_1^2$. At two distinct positive nodes $x_1,x_2$ of weights $h_1,h_2$, this is $h_1h_2(x_1-x_2)^2>0$. If $D>0$ compute

$$S=\frac{m_0m_3-m_1m_2}{D},\qquad P=\frac{m_1m_3-m_2^2}{D}.$$

The nodes are the roots of $x^2-Sx+P$: indeed $m_2=S m_1-Pm_0$, $m_3=S m_2-Pm_1$ and their linear system has nonzero determinant. Solve $h_1+h_2=m_0$, $x_1h_1+x_2h_2=m_1$ for the weights. Require distinct positive real roots, strictly positive weights, and equal ratios $h_1/x_1=h_2/x_2>0$. These ratios give $\sqrt\kappa$ and the weights themselves give the conductances. Thus the two-node case leaves no other freedom.

If $D=0$, a realizable contact measure with positive mass has a single node $x=m_1/m_0>0$. Check $m_j=m_0x^j$ for $0\le j\le3$. The node arises either from one active contact of strength $m_0$, with $\sqrt\kappa=m_0/x$, or from two equal contacts of strength $m_0/2$, with $\sqrt\kappa=m_0/(2x)$. No other allocation to two contacts is possible. These possibilities agree beyond their expansion coefficients. In the first model orient the active contact at zero and the insulated end at $L$. Compress its spatial profile onto $[0,L/2]$ by using $u(2x,t)$, and reflect this evenly across $L/2$ on the other half. The center derivative is continuous and zero by insulation; the folded profile solves the heat equation at diffusivity $\kappa/4$, with conductance $m_0/2$ at each end and initial trace one. The two compressed integrals add to the original total heat at each time. Uniqueness of semigroup evolution (or its eigenbasis coefficients) proves exact indistinguishability.

**Range for a whole record.** Require a bounded continuous real function on $t>0$ with limit $L$ at zero. Form $Z$ and require its four coefficient limits to exist. Reject negative $m_0$ or $D$. In the zero-mass case require $H\equiv L$. Otherwise apply the indicated node and weight tests, then check $Z(s)$ against the exact two-by-two response for every $s>0$ for a candidate triple. For the one-node case either candidate suffices by folding. Necessity has been established. Conversely, agreement gives the same Laplace transform as the candidate's heat content, hence the same curve. For instance, if $f$ is the bounded continuous difference, vanishing of its transform at $s=1,2,\ldots$ makes $f(-\log x)dx$ orthogonal to all monomials on $[0,1]$; polynomial approximation gives zero almost everywhere and continuity gives equality for all $t>0$. This last check matters for arbitrary input, since four leading coefficients alone need not certify the rest of its curve.

**Three-coefficient obstruction away from symmetry.** Normalize $a+b=1$, write $p=ab\in(0,1/4)$, and take $\sqrt\kappa=1-2p$. Then $m_0=m_1=1$ and $m_2=(1-3p)/(1-2p)^2$. Both $p=1/10$ and $p=3/14$ give $m_2=35/32$. In each case take the two real roots of $x^2-x+p$ as the contacts. They are positive and distinct, and the two pairs and diffusivities differ. Thus three leading coefficients fail within the identifiable two-node class, not only at the folded exceptional family.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=219), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §6.1.1, (6.1.1), (6.1.3)–(6.1.5), printed p. 209, for the interval heat equation, initial data and separated time factor; §6.1.3(b),(e) and §6.1.4, printed p. 212, for the Neumann and Robin alternatives and the constant Neumann mode. The cooling-curve inversion, the folding ambiguity, coefficient count and full range test are deductions here.
