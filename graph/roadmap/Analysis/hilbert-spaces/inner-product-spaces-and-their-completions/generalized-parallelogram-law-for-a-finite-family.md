# Generalized parallelogram law for a finite family

Let $x_1,\ldots,x_n$ be vectors in a real or complex Hilbert space, where $n\ge1$. Their pairwise squared distances satisfy

$$\sum_{1\le j<k\le n}\|x_j-x_k\|^2+\left\|\sum_{j=1}^n x_j\right\|^2=n\sum_{j=1}^n\|x_j\|^2.$$

Every unordered pair is counted once, and the vectors need not be orthogonal. In particular, with $m=n^{-1}\sum_j x_j$, the sum of pairwise squared distances is $n\sum_j\|x_j-m\|^2$. It vanishes precisely when all the vectors coincide. For two vectors the displayed formula is the usual parallelogram identity.

## Depends on

- [Hilbert space](hilbert-space.md): the norm comes from the inner product: $\|x\|^2=\operatorname{Re}\langle x,x\rangle$.

## Proof depends on

- [Normed vector space](../../banach-spaces/normed-spaces/normed-space.md): put $B(x,y)=\operatorname{Re}\langle x,y\rangle$, a symmetric real bilinear form by conjugate symmetry and additivity. The squared distance expands as $\|x_j\|^2+\|x_k\|^2-2B(x_j,x_k)$. Summing over $j<k$ counts each diagonal norm $n-1$ times. The squared norm of the total sum contributes one more copy of each diagonal norm and $+2B(x_j,x_k)$ for each pair. Addition cancels the cross terms and gives the identity. Replacing every $x_j$ by $x_j-m$ leaves the pairwise distances unchanged and makes the vector sum zero. The nonnegativity and definiteness of the norm show that the centered sum of squares vanishes exactly when every $x_j=m$.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, 2nd ed.](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=37), AMS Graduate Studies in Mathematics 157 (2014), §0.3. The finite-family identity is posed as an exercise in Problem 0.19, printed p. 25; see (0.47) for its two-vector specialization. The centered form follows by translating each vector by the mean.
- The mathlib Community, [*mathlib4*, `Mathlib/Analysis/InnerProductSpace/Basic.lean`, lines 640–655](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/InnerProductSpace/Basic.lean#L640-L655), for `inner_sum_smul_sum_smul_of_sum_eq_zero`: take both real weight lists to be $(1,\ldots,1,-n)$ on the original vectors followed by zero, using the real part of the inner product in the complex case.
