# Multiplication representation of a self-adjoint operator on a separable Hilbert space

Let $H$ be a separable complex Hilbert space and let $A$ be a self-adjoint operator on $H$. There exist a finite measure space $(M,\mu)$, a measurable real-valued function $f$ finite almost everywhere, and a unitary linear map $U:H\to L^2(M,\mu;\mathbb C)$ such that

$$x\in D(A)\ \Longleftrightarrow\ f\,Ux\in L^2(M,\mu;\mathbb C),\qquad UAx=f\,Ux\ \text{a.e.}\quad(x\in D(A)).$$

The function $f$ may be unbounded. No nonzero or finite-dimensional hypothesis is imposed on $H$.

## Depends on

- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [The adjoint of a partial linear map](../partial-hilbert-operators/adjoint-of-a-partial-linear-map.md)

## Proof depends on

- [Bounded-normal spectral multiplication](bounded-normal-spectral-multiplication.md)

## Proof outline

The resolvent $R=(A+iI)^{-1}$ of $A$ is an everywhere-defined bounded normal operator. Represent $R$ by multiplication by $r$. Since $R$ is injective, $r\ne0$ almost everywhere. Put $f=1/r-i$. The domain of $A$ is $\{x\in H:f\,Ux\in L^2(M,\mu;\mathbb C)\}=\operatorname{ran}R$, rather than the condition that $f$ itself belongs to $L^2$. Resolvent existence and these maximal-domain identities are conclusions derived from self-adjointness.

## Sources

- John B. Conway, *A Course in Functional Analysis*, second edition, Graduate Texts in Mathematics 96, Springer, 1990, Chapter X, §4, Theorem 4.19 gives a σ-finite multiplication representation of a normal operator on a separable Hilbert space. Specializing to self-adjointness gives a real symbol almost everywhere, by the adjoint/conjugation identity in Theorem 4.10(a). This real-symbol conclusion is the self-adjoint specialization, not an additional printed clause of Theorem 4.19. Chapter X, §4, Theorem 4.7 gives the maximal square-integrability domain.
- Michael Reed and Barry Simon, *Methods of Modern Mathematical Physics I: Functional Analysis*, revised and enlarged edition, Academic Press, 1980, §VIII.3, Theorem VIII.4 (the separable self-adjoint multiplication form).
- G. Teschl, [*Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe.pdf), Graduate Studies in Mathematics 99, AMS, 2009, §3.1, Lemma 3.4 and Theorem 3.7 (the resolvent and separable multiplication representation).

**Finite-measure reweighting.** From the σ-finite model, take a disjoint measurable partition $(E_n)$ with finite masses and $w=\sum_{n\ge1}2^{-n}(1+\mu(E_n))^{-1}1_{E_n}$. The finite measure $\nu=w\mu$ has the same null sets. The unitary $Vh=w^{-1/2}h$ leaves the symbol $f$ unchanged and satisfies $\int|f\,Vh|^2\,d\nu=\int|f\,h|^2\,d\mu$. Hence it preserves the maximal multiplication domain and operator values. The finite-measure statement follows without imposing an extra condition on $A$.
