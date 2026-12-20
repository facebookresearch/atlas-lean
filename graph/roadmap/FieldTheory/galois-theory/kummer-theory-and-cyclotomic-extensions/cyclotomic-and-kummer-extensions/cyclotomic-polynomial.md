# Modified cyclotomic polynomial over an integral domain

Let $R$ be an integral domain and $n$ a natural number. A *primitive $n$-th root of unity* in $R$ is an element $\zeta \in R$ with $\zeta^n = 1$ such that every natural number $j$ with $\zeta^j = 1$ is a multiple of $n$; for $n \ge 1$ this says that $\zeta$ has multiplicative order exactly $n$. The *modified $n$-th cyclotomic polynomial over $R$* is

$$\prod_{\zeta} (X - \zeta) \in R[X],$$

where for $n \ge 1$ the product runs over the primitive $n$-th roots of unity $\zeta$ in $R$, each taken once. For $n = 0$ the indexing set is empty by convention and the product is $1$. For $R=\mathbb C$ and positive $n$, this is the classical $\Phi_n$ in the cited references.

## Sources

- J. S. Milne, *Fields and Galois Theory*, version 5.10 (2022), <https://www.jmilne.org/math/CourseNotes/FT.pdf>,
  Chapter 5, section "Cyclotomic extensions", p. 64 (a primitive $n$-th root of $1$ in $F$ is an element of order
  $n$ in $F^\times$) and p. 65 (the definition of $\Phi_n$ and its expression as the product over the primitive
  $n$-th roots of $1$; the examples $\Phi_1, \Phi_2, \Phi_3$).
- Keith Conrad, *Cyclotomic extensions*, expository notes, PDF of 12 November 2025,
  <https://kconrad.math.uconn.edu/blurbs/galoistheory/cyclotomic.pdf>, §1, p. 2 (primitive $n$-th roots of unity)
  and §5, p. 9 (the explicit product over $e^{2\pi i k/n}$ with $(k, n) = 1$, and the table of $\Phi_1, \dots, \Phi_{10}$).
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [`Polynomial.cyclotomic'`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/Cyclotomic/Basic.lean#L63 "Polynomial.cyclotomic'").
