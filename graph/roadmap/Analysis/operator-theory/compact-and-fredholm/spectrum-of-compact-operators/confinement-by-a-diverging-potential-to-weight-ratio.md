# A diverging potential-to-weight ratio excludes essential Sturm–Liouville spectrum

On an open interval $I=(a,b)$ consider the scalar differential expression

$$\tau u=\frac{-(pu')'+qu}{r}$$

in complex $L^2(I,r\,dx)$, with $p,r>0$ almost everywhere and $1/p,q,r$ real and locally integrable. The maximal domain consists of the $u$ in this space for which $u,pu'$ have locally absolutely continuous representatives and $\tau u\in L^2(I,r\,dx)$. Let $A_0$ be its restriction to functions with compact support in $I$. Suppose the left endpoint is regular: $a$ is finite and $1/p,q,r$ are integrable from $a$ to an interior point. If

$$\lim_{x\uparrow b}\frac{q(x)}{r(x)}=+\infty,$$

then **every** self-adjoint extension $A$ of $A_0$ has empty essential spectrum. Here the essential spectrum is what remains after removing the isolated eigenvalues of finite multiplicity from the spectrum. The right endpoint may be finite or infinite; it is the ratio $q/r$, not $q$ alone, that appears in the hypothesis.

## Depends on

- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md): the Hilbert norm uses $\|u\|^2=\int_I |u|^2 r\,dx$; in particular a potential lower bound in the energy must dominate $r$.
- [Absolutely continuous function on an interval](../../../../MeasureTheory/real-functions/absolutely-continuous-functions/absolute-continuity-on-an-interval/absolutely-continuous-on-interval.md): the derivative in the outer divergence is that of the locally absolutely continuous quasi-derivative $pu^\prime$.
- [Densely defined Hilbert operators and their adjoints](../../spectral-theory/densely-defined-hilbert-operators-and-adjoints.md): the extensions in the statement act in the weighted Hilbert space and are self-adjoint on their respective domains. No fixed separated boundary condition is assumed.
- [Spectrum and eigenvalues of a closed operator](../../eigenvalue-inequalities/trial-space-estimates-for-self-adjoint-operators/spectrum-and-eigenvalues-of-a-closed-operator.md): the essential spectrum of $A$ is defined from its spectrum and its eigenvalues.

## Proof depends on

- [Fundamental theorem of calculus for absolutely continuous functions](../../../../MeasureTheory/real-functions/absolutely-continuous-functions/fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md): fix a real $E$, choose $N>E$, and take $c\in(a,b)$ so that $q\ge Nr$ almost everywhere on $(c,b)$. Use the densely defined compactly supported restriction there (Teschl, §9.1, Lemma 9.4, p. 220). For a vector $u$ in its domain put $v=pu'$. On a compact interior interval containing the support in its interior, $\bar u v$ is absolutely continuous and vanishes at both ends. Applying the fundamental theorem to its real and imaginary parts and using the product rule almost everywhere gives $-\int_c^b\bar u v'\,dx=\int_c^b |v|^2/p\,dx$. The latter is finite since $v$ is bounded on that compact interval and $1/p$ is locally integrable. Hence $\langle u,\tau u\rangle=\int_c^b(|v|^2/p+q|u|^2)\,dx\ge N\|u\|^2$ in the weighted Hilbert norm.
- [Representation of a densely defined closed nonnegative form](../../spectral-theory/spectral-measures-and-integrals/closed-nonnegative-form-representation.md): use the Friedrichs extension on the right: the nonnegative form of the compactly supported operator minus $NI$ closes to a nonnegative form, and shifting its representing operator back yields a self-adjoint realization bounded below by $N$. This bound concerns the chosen right realization; it need not be shown for all boundary conditions.
- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../spectral-theory/spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md): the lower bound puts the right spectrum in $[N,\infty)$, by spectral resolution. On $(a,c)$ both endpoints are regular, so the left realization has compact resolvent by the regular-interval case of Teschl’s Theorem 9.10 and has no essential spectrum. By the interior-cut theorem, the essential spectrum of the given $A$ is the union of those of these two chosen realizations. Neither contributes $E$. Choosing the cut separately for each real $E$ excludes the entire essential spectrum.

## Expansion

Attach the lower-bound-preserving Friedrichs extension of Teschl, Theorem 2.13, p. 80, the regular-interval compact-resolvent case of Theorem 9.10, p. 228, and the extension-independent union of essential spectra after an interior cut in Theorem 9.11, (9.34), p. 229.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, 2nd ed.](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=242), AMS Graduate Studies in Mathematics 157 (2014), §9.2, Problem 9.7, printed p. 230. The conclusion is posed as an exercise in Problem 9.7; its hint uses Theorem 9.11, (9.34), p. 229. For the compact resolvent on the cut-off regular interval see Theorem 9.10, (9.33), p. 228; for the realization preserving a form lower bound see Theorem 2.13, (2.62), p. 80. The coefficient and domain conventions are §9.1, (9.1)–(9.3), pp. 217–218, and (9.11), p. 220.
