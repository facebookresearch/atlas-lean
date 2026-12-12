# Pure point spectral type of the Cantor staircase multiplier

Let $C:[0,1]\to[0,1]$ be the standard middle-thirds Cantor staircase and let $A$ be multiplication by $C$ on complex $L^2((0,1),dx)$ with **Lebesgue measure**. Then $\sigma(A)=[0,1]$, whereas its eigenvalues are exactly the dyadic rationals strictly between zero and one. Every scalar spectral measure of $A$ is purely atomic. Thus its pure point spectral subspace is the entire Hilbert space; the absolutely continuous and singular continuous spectral subspaces are both zero.

## Depends on

- [Multiplication operator on $L^2$](../../integral-and-multiplication/multiplication-operators-on-l/lp-mul-clm.md): the staircase is bounded and real, so the multiplication map is bounded and is its own adjoint.
- [Projection-valued measures on a Hilbert space](../projection-valued-measures.md): for spectral projections $P(E)$ the scalar measure of $v$ is $\mu_v(E)=\|P(E)v\|^2$.

## Proof depends on

- [Eigenvalues of a multiplication operator on $L^2$, measurable multiplier](../../integral-and-multiplication/multiplication-operators-on-l/has-eigenvalue-lp-mul-clm-iff-of-measura.md): at stage $n\ge1$ remove the middle third of each of the $2^{n-1}$ intervals left at the preceding stage. In order from left to right, $C$ is constant on those new gaps with successive values $(2j+1)/2^n$, $0\le j<2^{n-1}$. Indeed each old surviving interval spans a dyadic value interval of length $2^{1-n}$; the staircase assigns its midpoint to the central gap and divides its value interval equally between the two surviving thirds. Each gap has positive length $3^{-n}$, and the set left after all stages is null: after stage $n$ the length remaining is $(2/3)^n$. These are therefore exactly the values with positive-measure level sets.
- [Spectrum of an L² multiplication operator with measurable multiplier](../../integral-and-multiplication/multiplication-operators-on-l/spectrum-lp-mul-clm-of-measurable.md): every neighborhood of every point in $[0,1]$ contains one of these dyadic values and its inverse image contains the corresponding gap. Outside $[0,1]$ a whole neighborhood misses the staircase range. Its essential range, hence its spectrum, is precisely that closed interval.
- [Arbitrary-Hilbert spectral resolution and measurable calculus](../unbounded-self-adjoint-and-trace-class-operators.md): up to a null set the interval is the disjoint union of the gaps. On each gap $G$, $A$ acts by the scalar $d_G$ equal to its plateau value. For a Borel $E$, multiplication by the indicator of the union of the gaps with $d_G\in E$ gives orthogonal projections, strongly countably additive by disjointness and the $L^2$ tail bound. Integrating the coordinate against this family multiplies by $d_G$ on every gap, hence gives $A$. Uniqueness of the spectral resolution identifies this family with $P$. Thus $\mu_v=\sum_G (\int_G|v|^2\,dx)\delta_{d_G}$, a countable sum of atoms for every $v$.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=129), AMS Graduate Studies in Mathematics 157 (2014), §3.2, Problem 3.15, printed p. 117. Finding the spectrum and spectral types of this multiplier is posed as an exercise in Problem 3.15. The staircase construction is the example following Lemma A.47, pp. 338–339; (3.67)–(3.69), p. 113, describe spectral projection by inverse image.
