# Reachable states and the cost of a permanent displacement for a half-line wave

Let $c,T>0$. Start the real wave equation $u_{tt}=c^2u_{xx}$ on $x>0$ from zero displacement and velocity. Drive it by the increasing-coordinate endpoint derivative $u_x(0,t)=q(t)$, with real $q\in L^2(0,T)$ extended by zero outside that interval. Use the energy solution obtained by completing smooth boundary inputs. Its states $(U,V)=(u(\cdot,T),u_t(\cdot,T))$ are exactly the pairs satisfying

$$
U\in H^1(0,\infty),\quad U=0\ \text{a.e. on }(cT,\infty),\qquad V=-cU'.
$$

Every reachable pair has exactly one control up to equality almost everywhere: $q(s)=U'(c(T-s))$ for $0<s<T$. Its wave energy at and after time $T$ is $E=c^3\int_0^T q^2\,ds$, using $E=\tfrac12\int_0^\infty (u_t^2+c^2u_x^2)\,dx$. After the pulse, the displacement is constant on $0<x<c(t-T)$ with value $D=-c\int_0^T q(s)\,ds$. For a prescribed $D$, the least possible wave energy is $cD^2/T$, attained exactly by $q=-D/(cT)$ almost everywhere on $(0,T)$. This is a statement about energy, not the squared $L^2$ norm of the displacement: if $D\ne0$, the latter grows linearly after switch-off.

## Depends on

- [Sobolev class `W^{k,p}(U)`](../../function-spaces/sobolev-classes-on-space-time-cylinders/mem-sobolev-on.md): $H^1=W^{1,2}$ requires both the displacement and its weak first derivative to be square-integrable. Reachability here concerns the pair at the single time $T$.
- [Wave Energy](../../partial-differential-equations/riemann-problem-for-hyperbolic-systems/linear-hyperbolic-and-symmetric-systems/wave-energy.md): use the standard wave energy density on the half-line. It depends on the velocity and slope, not on a spatially constant displacement.

## Proof depends on

- [D'Alembert's formula for the wave equation on the line](../../partial-differential-equations/wave-equation-on-the-line/d-alembert-s-formula.md): zero initial data leave only the outgoing characteristic profile supplied by the endpoint. Write $Q(v)=\int_0^v q(s)\,ds$ with $q$ extended by zero. For smooth compactly supported inputs $u(x,t)=-cQ(t-x/c)$ gives the imposed derivative and zero initial traces, agrees with the zero solution ahead of the front, and satisfies the equation. Differentiation gives $u_x=q(t-x/c)$ and $u_t=-c q(t-x/c)$. For $L^2$ inputs use smooth approximation: on each finite time interval the primitives converge uniformly by Cauchy–Schwarz, the displacement is supported in $[0,ct]$, and change of variable gives $L^2$ convergence of both derivatives uniformly in time. Thus these same formulas specify the completed solution.
- [Fundamental theorem of calculus for absolutely continuous functions](../../../MeasureTheory/real-functions/absolutely-continuous-functions/fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md): conversely take the absolutely continuous interval representative of a candidate $U$. Its zero tail forces $U(cT)=0$. Integrating its derivative back from $cT$ proves that the displayed control reaches $U$; the velocity then agrees by $V=-cU^\prime$. The slope formula forces this control uniquely. At $t\ge T$ the derivatives occupy only $c(t-T)<x<ct$ and their energy integrates to $c^3\int_0^Tq^2$. Behind this interval the primitive has attained $Q(T)$. In fact $\|u(\cdot,t)\|_2^2=c(t-T)D^2+c^3\int_0^T Q(s)^2\,ds$ by splitting at $c(t-T)$.
- [Cauchy–Schwarz inequality in an inner product space](../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md): $D^2=c^2|\int_0^T q|^2\le c^2T\int_0^Tq^2$. Equality requires $q$ to be constant almost everywhere, and its prescribed integral determines that constant, including when $D=0$.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=79), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §2.6.1, Example 2.6.2(a), (2.6.13)–(2.6.16), printed p. 69, and Remark 2.6.1, p. 70. The source gives the zero-data characteristic response and explains the corner normalization. The exact reachable space for square-integrable inputs, the post-pulse displacement and the minimum-energy control are deductions.
