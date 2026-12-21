# Comparing the two constructions of short-complex homology

In a category with zero morphisms, for $A\xrightarrow{f}B\xrightarrow{g}C$ with zero composite, choose a kernel $i:K\to B$ of $g$ and the cokernel $p:K\to H_l$ of the induced map from $A$. Dually choose a cokernel $q:B\to Q$ of $f$ and a kernel $j:H_r\to Q$ of the induced map to $C$. Homology data consist of these choices and an isomorphism $e:H_l\to H_r$ such that $jep=qi$.

## Idea

For modules, one construction first selects the cycles and then quotients; the other first quotients by boundaries and then selects a kernel. The comparison equation identifies the same class in both constructions.

## Statements

- [Comparing the two constructions of short-complex homology — definition](statement.md) (`CategoryTheory.ShortComplex.HomologyData`)

## In Mathlib

- [Choose the kernel first and form a cokernel inside it (`CategoryTheory.ShortComplex.LeftHomologyData`)](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Homology/ShortComplex/LeftHomology.lean#L46 "CategoryTheory.ShortComplex.LeftHomologyData")
- [Choose the cokernel first and form a kernel inside it (`CategoryTheory.ShortComplex.RightHomologyData`)](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Homology/ShortComplex/RightHomology.lean#L44 "CategoryTheory.ShortComplex.RightHomologyData")
- [Form the canonical factor from the abelian image of the incoming arrow to the kernel of the outgoing arrow (`CategoryTheory.ShortComplex.abelianImageToKernel`)](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Homology/ShortComplex/Abelian.lean#L48 "CategoryTheory.ShortComplex.abelianImageToKernel")
- [Construct the map between image and kernel subobjects when these exist (`imageToKernel`)](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Homology/ImageToKernel.lean#L40 "imageToKernel")
