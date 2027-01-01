# Recovering a generator from quadratic survival loss

Let $A$ be a possibly unbounded self-adjoint operator on a nonzero complex Hilbert space $H$, with the inner product linear in the second variable, and let $U_A(t)=e^{-itA}$. For each unit vector $v$, observe the loss of squared return amplitude near time zero. The extended limit

$$
 L_A(v)=\lim_{t\to0,\ t\ne0}\frac{1-|\langle v,U_A(t)v\rangle|^2}{t^2}
$$

exists in $[0,\infty]$. It is finite exactly when $v\in D(A)$; there it equals $\|Av\|^2-\langle v,Av\rangle^2$. Outside $D(A)$ the limit is $+\infty$, even when the spectral first moment is undefined. In particular any one sequence of nonzero real measurement times tending to zero suffices for these conclusions. No second operator derivative or membership in $D(A^2)$ is required.

For two self-adjoint operators $A,B$ on the same space, the following are equivalent:

- $L_A(v)=L_B(v)$ for **every** unit vector, with infinity included as a value.
- Their domains agree, and on that domain $B=\sigma A+cI$ for one sign $\sigma\in\{-1,1\}$ and one scalar $c\in\mathbb R$, independent of the state.

Thus state-by-state losses determine the domain and the generator up to exactly time reversal and an additive scalar. The ambiguities really persist even for all-time measurements of the squared return amplitudes. The data here are indexed by the vectors themselves, not given as a set of possible loss values or only as a supremum over states.

## Depends on

- [Densely defined Hilbert operators and their adjoints](../../../../operator-theory/spectral-theory/densely-defined-hilbert-operators-and-adjoints.md)
- [Projection-valued measures on a Hilbert space](../../../../operator-theory/spectral-theory/spectral-measures-and-integrals/projection-valued-measures.md)
- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../../../operator-theory/spectral-theory/spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md)
- [The unitary exponential of a self-adjoint operator](../../../../operator-theory/spectral-theory/partial-hilbert-operators/unitary-evolution-and-product-formulas/unitary-exponential-and-its-domain.md)

## Proof depends on

- [Spectral integration against a projection-valued measure](../../../../operator-theory/spectral-theory/spectral-measures-and-integrals/spectral-integration-against-a-pvm.md)
- [Fubini's theorem for iterated integrals](../../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md)
- [Dominated convergence theorem along a countably generated filter](../../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)
- [Fatou's lemma](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/fatou-s-lemma/fatou-lemma.md)
- [Cauchy–Schwarz inequality in an inner product space](../../../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md)

## Expansion

A good expansion links:

- a page stating that for a self-adjoint operator $A$ and a vector $v$ with spectral measure $\mu_v$, $v\in D(A)$ exactly when $\int x^2\,d\mu_v<\infty$, and then $\|Av\|^2=\int x^2\,d\mu_v$ and $\langle v,Av\rangle=\int x\,d\mu_v$ (Teschl, Theorem 3.2, (3.29)–(3.30), printed p. 104);
- a page stating the composition rule $g(h(A))=(g\circ h)(A)$ for a real Borel function $h$ and a bounded Borel function $g$, which gives $e^{-it(\sigma A+cI)}=e^{-itc}e^{-i\sigma tA}$;
- a page stating that if symmetric operators $A,B$ with a common dense domain $D$ satisfy $\|u\|^2(\|Au\|^2-\|Bu\|^2)=\langle u,(A-B)u\rangle\langle u,(A+B)u\rangle$ for all $u\in D$, then $A-B$ or $A+B$ is a real multiple of the identity on $D$.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=116), 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), §3.1, (3.26), printed p. 103, for the square-integrability domain; §5.1, Theorem 5.1(i), printed pp. 145–146, for the unitary group $e^{-itA}$ of a self-adjoint operator. The main result is derived here.
