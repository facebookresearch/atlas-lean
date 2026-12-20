# Contraction followed by deletion

For matroids $N,M$ on a common ambient type, $N$ is a minor of $M$ if and only if some sets $C,D$ satisfy $N=(M/C)\setminus D$. Here contraction by $C$ treats those elements as already spanned, and deletion of $D$ restricts to the remaining ground set. The definition does not require $C,D$ to be disjoint or contained in the ground set. Taking both empty gives $M$ itself.

Source: Mathlib, [`Matroid.IsMinor`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Combinatorics/Matroid/Minor/Order.lean#L47 "Matroid.IsMinor").
