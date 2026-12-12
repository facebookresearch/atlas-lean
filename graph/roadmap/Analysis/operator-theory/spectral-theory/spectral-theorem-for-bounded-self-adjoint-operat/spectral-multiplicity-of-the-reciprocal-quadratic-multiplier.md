# Spectral multiplicity of the reciprocal quadratic multiplier

Let $A$ on complex $L^2(\mathbb R,dx)$ multiply by $a(x)=1/(1+x^2)$. Its spectrum is $[0,1]$, entirely absolutely continuous, with spectral multiplicity two. Its pure point and singular continuous spectral subspaces are zero. Multiplicity here means the minimum number of mutually orthogonal cyclic subspaces whose closed sum is the whole space; a cyclic subspace is generated from one vector by bounded Borel functions of $A$.

## Depends on

- [Multiplication operator on $L^2$](../../integral-and-multiplication/multiplication-operators-on-l/lp-mul-clm.md): $a$ is real, continuous and bounded, so its multiplication operator is bounded and self-adjoint.
- [Projection-valued measures on a Hilbert space](../projection-valued-measures.md): the scalar measure of a vector $v$ is $E\mapsto\|P(E)v\|^2$ for the spectral projections $P(E)$.

## Proof depends on

- [Change of variables in the Lebesgue integral on the line](../../../real-functions/integration/change-of-variables-on-an-interval.md): for $0<s<1$ put $r(s)=\sqrt{(1-s)/s}$ and $J(s)=|r^\prime(s)|=1/(2s^{3/2}\sqrt{1-s})$. The inverse branches $r$ and $-r$ parametrize the two open half-lines. Changing variables on each branch shows that $Uf(s)=\sqrt{J(s)}(f(r(s)),f(-r(s)))$ preserves the squared norm from $L^2(\mathbb R)$ to $L^2((0,1),ds;\mathbb C^2)$. It is onto: given $(v_1,v_2)$, take $f(x)=v_j(a(x))/\sqrt{J(a(x))}$ on the positive and negative half-lines respectively ($j=1,2$). The same substitution verifies integrability and independence of representatives. A single point at $x=0$ has no effect.
- [Spectrum of an L² multiplication operator with measurable multiplier](../../integral-and-multiplication/multiplication-operators-on-l/spectrum-lp-mul-clm-of-measurable.md): the essential range is $[0,1]$: every neighborhood of a point there has positive-measure inverse image and no point outside has this property. In the new variables $UAU^{-1}$ is multiplication by $s$ in both coordinates. Its projection for a Borel set $E$ multiplies both by $1_E$: these projections are countably additive on vectors by disjointness, and integration of the coordinate against them gives the stated multiplier. Thus each scalar measure has density $(|v_1(s)|^2+|v_2(s)|^2)1_{(0,1)}(s)$ with respect to Lebesgue measure.
- [Arbitrary-Hilbert spectral resolution and measurable calculus](../unbounded-self-adjoint-and-trace-class-operators.md): by this spectral resolution, bounded Borel functions act by the same scalar factor on both coordinates. The two constant coordinate unit vectors generate the separate coordinate spaces: bounded Borel functions are dense in $L^2(0,1)$ by truncating measurable representatives (modulo null sets). But a nonzero vector $v=(v_1,v_2)$ cannot generate both spaces: $(-\overline{v_2},\overline{v_1})$ has the same norm and is pointwise orthogonal to $v$, hence orthogonal to every scalar multiple $g(s)v(s)$. This proves that two generators are necessary as well as sufficient.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=131), AMS Graduate Studies in Mathematics 157 (2014), §3.3, Problem 3.20, printed p. 119. The spectrum, its types and its multiplicity for this particular multiplier are posed as an exercise in Problem 3.20. See (3.67)–(3.71), p. 113, for change of spectral variable, and the definition of spectral multiplicity on pp. 106–107. The two-branch realization above supplies the calculation.
