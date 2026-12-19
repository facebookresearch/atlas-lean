# Inversion reverses the order of positive self-adjoint operators

Let $A$ and $B$ be self-adjoint operators on a complex Hilbert space $H$, each bounded below by a positive constant. Write $A\le B$ when the form domain of $B$ lies in that of $A$ and $\|A^{1/2}u\|^2\le\|B^{1/2}u\|^2$ for every $u$ in the form domain of $B$; for bounded operators this is $\langle A\varphi,\varphi\rangle\le\langle B\varphi,\varphi\rangle$ for all $\varphi\in H$. Then

$$A\le B\iff B^{-1}\le A^{-1},$$

where the inverses are bounded and $B^{-1}\le A^{-1}$ means $\langle B^{-1}u,u\rangle\le\langle A^{-1}u,u\rangle$ for all $u\in H$.

The source of the application, Lemma 4.4 of De Gaspari and Haunschmid-Sibitz ([arXiv:2404.07728v2](https://arxiv.org/abs/2404.07728v2), p. 10), states it for self-adjoint operators $A$, $B$ with $0<A\le B\iff0<B^{-1}\le A^{-1}$, calls it well known and gives neither hypotheses nor proof. The form above is Kato's Theorem VI.2.21 at the resolvent parameter $\zeta=0$.

## Sources

- T. Kato, *Perturbation Theory for Linear Operators*, Classics in Mathematics, reprint of the 1980 edition (corrected printing of the second edition), Springer, 1995, [the scan read](https://www.maths.ed.ac.uk/~v1ranick/papers/kato1.pdf): Chapter VI, §2, the order relation (2.17) for forms, operators and Theorem 2.21 (for selfadjoint operators bounded from below, $H_1\ge H_2$ implies $R(\zeta,H_1)\le R(\zeta,H_2)$ for real $\zeta$ below both lower bounds, and conversely if it holds for one such $\zeta$), p. 330.
- G. De Gaspari and L. A. Haunschmid-Sibitz, *$(\log t)^{2/3}$-superdiffusivity for the 2d stochastic Burgers equation*, [arXiv:2404.07728v2](https://arxiv.org/abs/2404.07728v2) (2 December 2024), Definition 4.3 and Lemma 4.4, p. 10 (the statement as used there).
