# Periodic potentials from marked current curves

On an oriented circle of known length $L>0$, let $V$ be an unknown continuous real potential. Fix a labeled point $z$. For a positive tilt $F$ and a bounded periodic potential $W$ (including the probes below), impose the following **model and transmission law**: the stationary density $\rho$ integrates to one in ordinary length, $u=e^W\rho$ is periodic and absolutely continuous, and the current $j_W(F)$ is constant with

$$u'=Fu-j_W(F)e^W\quad\text{almost everywhere}.$$

In particular $u$ is continuous across each jump of $W$, not necessarily $\rho$. The diffusivity and the scale relating height to the exponent are both one. Define the measured resistance $R_W(F)=(1-e^{-FL})/j_W(F)$. Choose any two distinct nonzero real heights $h_1,h_2$. At height $h$, raise $V$ by $h$ on the forward arc $[z,z+w)$ of width $w$ and do not change it elsewhere. The data are the two curves

$$D_h(F)=\lim_{w\downarrow0}\frac{R_{V+h\mathbf1_{[z,z+w)}}(F)-R_V(F)}{w},\qquad h=h_1,h_2,$$

known exactly on any nonempty open interval of positive tilts. This is a derivative in **width at fixed height**, not in barrier height. No stationary density is measured.

These two curves determine the whole labeled $V$ up to one additive constant. Invert each as the finite Laplace transform of a continuous function $K_h$ on $[0,L]$; the proof gives a data-only construction and test. For each separation $s$ solve the two real linear equations

$$K_h(s)=(e^h-1)A(s)+(e^{-h}-1)B(s),\qquad h=h_1,h_2.$$

The exact range conditions after inversion are $A,B>0$, $B(0)=B(L)=1$, and $A(s)B(L-s)=1$ for every $s\in[0,L]$. Then

$$V(z+s)-V(z)=\log B(s).$$

If the unmarked resistance is also supplied, it has to equal the forward curve of this reconstructed profile. Without marking, distinct smooth potentials not related by translation or an additive constant can give the same current at every tilt. One marked height already suffices under the nonvanishing test below, and for each fixed continuous potential at most countably many heights fail that test.

## Depends on

- [The one-sided Laplace transform](../../../harmonic-analysis/integral-transforms/laplace-transform/laplace.md): all transforms here are with respect to the separation in space, not time. For a continuous $K$ on $[0,L]$ write $\mathcal L K(F)=\int_0^L e^{-Fs}K(s)ds$; extend the integrand by zero outside that interval. Endpoint values of its *continuous representative* are recovered by limits from the interior, not from masses at those endpoints.

## Proof depends on

- [Oriented integral balance law](has-deriv-at-integral-of-local-conservat.md): source-free stationarity in one dimension motivates using a constant current; for the discontinuous probe the precise law is imposed above, rather than differentiating a jump in the potential. Multiply the first-order equation by $e^{-Fx}$ and integrate from $x$ to $x+L$, using periodicity. This forces

$$u(x)=\frac{j_W(F)}{1-e^{-FL}}\int_0^L e^{-Fs+W(x+s)}ds.$$

Conversely the right side is periodic and absolutely continuous: in the integrating-factor coordinate it is an integral of $e^{-Fy+W(y)}$ with translated endpoints. Differentiation almost everywhere gives the required equation. Normalizing $e^{-W}u$ yields the unique solution with positive $j_W$, and

$$R_W(F)=\int_0^L e^{-Fs} C_W(s)ds,\qquad C_W(s)=\int_0^L e^{W(x+s)-W(x)}dx.$$

This is also the promised check of an additional unmarked record. It shows that adding a constant is invisible. So is replacement by $\widetilde V(x)=-V(-x)$, since the change $y=-x-s$ gives $C_{\widetilde V}(s)=C_V(s)$. For example on length $2\pi$ use $V(x)=\cos x+\cos(2x)$. The negative reflected potential cannot be its translate plus a constant: their means force the constant to vanish, and the first harmonic would force translation by $\pi$, which leaves the second harmonic unchanged.

For fixed $0<s<L$ and sufficiently small $w$, the marked arc and its translate by $-s$ are disjoint. In the integral for $C$ the arc where $x+s$ is marked gains the factor $e^h$, whereas the arc where $x$ is marked gains $e^{-h}$. Dividing by $w$ and letting $w$ decrease, continuity of $V$ gives the two limits

$$A(s)=e^{V(z)-V(z-s)},\qquad B(s)=e^{V(z+s)-V(z)}.$$

Uniformly in $s,w$, the changed part has length at most $2w$ and the bounded exponential integrand changes by at most a constant depending only on $V,h$. Dominated convergence in $s$ gives $D_h=\mathcal L K_h$ with the displayed kernel. At separation $s=0$ itself, $C_W(0)=L$ for *every* probe and the width derivative there is zero. The continuous representative of the interior limiting kernel instead has $K_h(0)=K_h(L)=e^h+e^{-h}-2$. These statements are compatible: a single separation (also its periodic copy) changes no Laplace integral. Using the derivative at the coincidence point as a boundary condition would wrongly reject genuine data.
- [Laplace transforms at the nonnegative integers determine a finite measure on the half-line](../../../harmonic-analysis/integral-transforms/laplace-transform/uniqueness-of-laplace-transforms-for-finite-nonn.md): the compact-interval transform is entire and determined from any open tilt interval. If two continuous kernels agree in transform there, the identity theorem gives agreement at all nonnegative integers; applying the linked finite-measure uniqueness to the positive and negative parts of their difference shows equality everywhere by continuity. Here is one explicit construction that also tests proposed, not necessarily admissible, records. Fix an interior $F_*$ in the observed interval and require real data with derivatives there of all orders. For each $r\ge0$ assign the moment $m_r=(-1)^r D_h^{(r)}(F_*)/L^{r+1}$. For true data it equals $\int_0^1 t^r f(t)dt$, with $f(t)=e^{-F_*Lt}K_h(Lt)$. Extend $t^r\mapsto m_r$ linearly to polynomials. Evaluate this functional on

$$b_{j,N}(t)=(N+1)\binom Nj t^j(1-t)^{N-j},\qquad 0\le j\le N,$$

and linearly interpolate the answers at $j/N$ for $N\ge1$. Require uniform convergence on $[0,1]$ and call the limit $f$. For a true continuous $f$ these polynomials are probability densities: by integrating monomials against them (integration by parts), their means are $(j+1)/(N+2)$ and their variances are $(j+1)(N-j+1)/[(N+2)^2(N+3)]$. The means converge uniformly to the nodes and the variances uniformly to zero. Uniform continuity of $f$ and Chebyshev's inequality now give uniform convergence of the averages to $f(j/N)$ and hence of the interpolants to $f$. In the proposed-data test set $K_h(s)=e^{F_*s}f(s/L)$ and verify its actual transform equals the entire observed curve on the given interval. This last check excludes functions whose local derivatives alone would give a misleading candidate. No numerical stability is asserted for this inversion.

Write $u_i=e^{h_i}-1\ne0$. Since $e^{-h_i}-1=-e^{-h_i}u_i$, the determinant of the two-height system is $u_1u_2(e^{-h_1}-e^{-h_2})\ne0$. Its solution is continuous and unique. The range conditions are necessary by the expressions for $A,B$. Conversely they make $\log B(s)$ a continuous labeled periodic potential normalized at $z$, and enforce precisely its reflected reciprocal expression for $A$. Its two marked curves therefore reproduce the data. Its unmarked resistance, if requested, is uniquely predicted by the forward formula.

**One height and the exceptional heights.** With $h\ne0$, set $E=e^h$ and $U(s)=K_h(s)/(E-1)$. For compatible data, reciprocity gives

$$U(s)=A(s)-B(s)/E,\qquad U(L-s)=\frac{U(s)}{A(s)B(s)}.$$

At every $s$ where $U(s)\ne0$, the product $P=U(s)/U(L-s)$ is positive and determines both factors:

$$A(s)=\tfrac12\big(U(s)+\sqrt{U(s)^2+4P/E}\big),\qquad B(s)=P/A(s).$$

If the nonzero set is dense, continuity fills in every missing value, and one height identifies the potential. For a range test on this subclass also require that the formulas are defined with positive product there, extend continuously, satisfy the earlier positivity, endpoint and reciprocity conditions, and reproduce the one kernel. Failure of density alone does not establish nonuniqueness. The zero set is exactly the level set $V(z+s)+V(z-s)-2V(z)=h$. Failure of density means there is an open interval on which this continuous function is identically $h$. Distinct such values have disjoint level sets with nonempty interior, each containing a rational multiple of $L$, so at most countably many nonzero heights fail. This is a fixed-potential assertion; two distinct known nonzero heights give unconditional recovery without any density test.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=28), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §1.4.2, Example 1.4.4, (1.4.8), printed p. 18, for ordinary diffusive flux and source-free conservation. The positive tilt and the transmission law for a marked potential are model hypotheses here. The current-curve inversion, compatibility conditions, single-height result and indistinguishability statements are deductions here.
