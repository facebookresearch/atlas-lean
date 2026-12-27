# Selected subordinate directions carry the singular measure

Let $H_\alpha$ be the self-adjoint realization of $\tau u=r^{-1}(-(pu')'+qu)$ in $L^2((a,b),r\,dx)$, with real locally integrable $p^{-1},q,r$ and $p,r>0$ almost everywhere. The left endpoint $a$ is finite and regular (the three coefficients are integrable up to $a$); $b$ is limit point (no extra boundary condition there). Set $u^{[1]}=pu'$ and use the left condition $\cos\alpha\,u(a)-\sin\alpha\,u^{[1]}(a)=0$. Solutions have locally absolutely continuous $u,u^{[1]}$. Write $\mu_\alpha$ for the scalar spectral measure in the transform normalized by the solution with left data $(\sin\alpha,\cos\alpha)$. For real energy $E$, set $\|u\|_x^2=\int_a^x|u|^2r\,dt$. A nonzero solution of $\tau u=Eu$ is sequentially subordinate at $b$ if $\liminf_{x\uparrow b}\|u\|_x/\|v\|_x=0$ for some independent solution $v$ at the same energy. Let $S_\alpha$ be the real energies for which the solution with left data $(u(a),u^{[1]}(a))=(\sin\alpha,\cos\alpha)$ is sequentially subordinate at $b$. The singular component of $\mu_\alpha$ is carried by $S_\alpha$ (including its pure point and singular continuous parts). This is a minimal carrier in the measure sense: every measurable subset of $S_\alpha$ that is null for this component is Lebesgue-null. Consequently, on an open interval where **no** real energy admits a subordinate solution, every choice of the left boundary angle has purely absolutely continuous spectrum there. The carrier is not asserted to be the closed topological support.

## Depends on

- [Endpoint normalization of the Weyl solution](../../../../operator-theory/spectral-theory/spectrum-of-self-adjoint-operators/subordinacy-and-weyl-boundary-values/endpoint-normalization-of-the-weyl-solution.md)
- [Truncated norms and sequential subordinacy](../../../../operator-theory/spectral-theory/spectrum-of-self-adjoint-operators/subordinacy-and-weyl-boundary-values/truncated-norms-and-sequential-subordinacy.md)
- [Densely defined Hilbert operators and their adjoints](../../../../operator-theory/spectral-theory/densely-defined-hilbert-operators-and-adjoints.md)
- [The space $L^p$ of a measure](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Absolutely continuous function on an interval](../../../../../MeasureTheory/real-functions/absolutely-continuous-functions/absolute-continuity-on-an-interval/absolutely-continuous-on-interval.md)
- [Linearly independent family](../../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/bases/linear-independent.md)
- [Lebesgue decomposition of a measure](../../../../../MeasureTheory/signed-vector-measures/absolute-continuity-and-decomposition-of-vector/radon-nikodym-theorem-for-signed-measures/lebesgue-decomposition-of-a-measure.md)
- [Lebesgue measure on the real line](../../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure.md)

## Proof depends on

- [Essential closure of energies without a subordinate solution](essential-closure-of-energies-without-a-subordinate-solution.md): the no-subordinate set does not depend on the angle. An interval contained in it is disjoint from the selected subordinate set for each angle, so the carrier statement excludes singular mass there.

## Expansion

Attach the selected-direction Weyl test in Corollary 9.25 and the singular carrier and full boundary-limit results in (3.79), Theorem 3.27 and Corollary 3.29: the exceptional set where the modulus is unbounded without imaginary-part blow-up is Lebesgue-null.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=256), 2nd ed., AMS Graduate Studies in Mathematics 157, §9.5, (9.92), (9.94)–(9.95), p. 243, Theorem 9.27 and the interval observation just below its proof, p. 244; the scalar singular carrier in §3.2, (3.79), p. 116, and minimality convention on p. 338.
