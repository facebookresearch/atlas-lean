# Comparing the two constructions of short-complex homology — definition

In a category with zero morphisms, for $A\xrightarrow{f}B\xrightarrow{g}C$ with zero composite, choose a kernel $i:K\to B$ of $g$ and the cokernel $p:K\to H_l$ of the induced map from $A$. Dually choose a cokernel $q:B\to Q$ of $f$ and a kernel $j:H_r\to Q$ of the induced map to $C$. Homology data consist of these choices and an isomorphism $e:H_l\to H_r$ such that $jep=qi$.

Source: Mathlib, [`CategoryTheory.ShortComplex.HomologyData`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Homology/ShortComplex/Homology.lean#L49 "CategoryTheory.ShortComplex.HomologyData").
