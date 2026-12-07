# Finite-spectrum approximation at real rank zero

Let $A$ be a unital complex $C^*$-algebra of real rank zero: the invertible self-adjoint elements are norm dense in the self-adjoint part of $A$. For every self-adjoint $a\in A$ and every $\varepsilon>0$, there is a self-adjoint $b\in A$ with finite spectrum in $A$ and $\lVert a-b\rVert<\varepsilon$.

## Depends on

- [C*-algebras](../cstar-foundations/cstar-algebra.md)

## Proof sketch

Choose $M>\lVert a\rVert+1$ and a finite partition of $[-M,M]$ of mesh less than $\varepsilon/2$. For each partition point $t$, the self-adjoint elements $h$ for which $h-t1$ is invertible form an open dense set: this is the translate by $t1$ of the invertible self-adjoint elements. The intersection of these finitely many open dense sets is dense. Choose $h$ from the intersection with $\lVert a-h\rVert<\min(1,\varepsilon/2)$.

The real spectrum of $h$ lies in $(-M,M)$ and avoids the partition points. On its intersection with each partition interval, choose a constant value in that interval. This gives a continuous real-valued function $f$ on the spectrum of $h$, of finite range, with $\lvert f(s)-s\rvert$ bounded by the mesh. Set $b=f(h)$ by continuous functional calculus. Real-valuedness makes $b$ self-adjoint, spectral mapping gives $\sigma_A(b)=f(\sigma_A(h))$, and the isometry of the functional calculus gives $\lVert b-h\rVert<\varepsilon/2$. The triangle inequality gives the asserted approximation.

## Proof depends on

- [The spectrum of a Hermitian element is real](../spectra-of-elements-in-c-algebras/cstar-hermitian-real-spectrum.md)

## Expansion

1. For a self-adjoint element $h$ of a unital complex $C^*$-algebra, construct the unital real continuous functional calculus from continuous real-valued functions on the real spectrum of $h$. It sends the identity function to $h$ and takes values in the self-adjoint part of the algebra.
2. Establish spectral mapping for that calculus and the identification of the real spectrum of a self-adjoint element with its ordinary complex spectrum under $\mathbb R\hookrightarrow\mathbb C$. In particular the image of a finite-range continuous real-valued function has finite complex spectrum.
3. Establish the sup-norm isometry for this calculus. Apply it to the difference of the finite-range function and the identity function on the spectrum to control the approximation in the $C^*$-norm.

## Sources

- István Kovács, *Invertibility-preserving maps of C\*-algebras with real rank zero*, Abstract and Applied Analysis 2005:6, 685–689, [open published PDF](https://www.maths.tcd.ie/EMIS/journals/HOA/AAA/Volume2005_6/356539.pdf), §1 (unital complex algebras and norm density), Definition 2.3 and Theorem 2.4, p. 686. Theorem 2.4 cites Brown and Pedersen, *C\*-algebras of real rank zero*, J. Funct. Anal. 99 (1991), 131–149, Theorem 2.6.

- The mathlib Community, *mathlib4*, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [real unital calculus for self-adjoint elements](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/CStarAlgebra/ContinuousFunctionalCalculus/Instances.lean#L230-L238); [identity, spectral mapping, and self-adjoint output](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/CStarAlgebra/ContinuousFunctionalCalculus/Unital.lean#L248-L258); [the real-to-complex spectrum comparison](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/CStarAlgebra/Spectrum.lean#L197-L206); [the sup-norm isometry](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/CStarAlgebra/ContinuousFunctionalCalculus/Isometric.lean#L62-L64).
