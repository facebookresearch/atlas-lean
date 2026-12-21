# The shift on a cochain complex

For a preadditive category C and an integer n, the shift functor on integer-graded cochain complexes takes a complex $K$ to the complex with term $K^{i+n}$ in degree $i$ and differential (−1)ⁿ times the differential in K at degree i+n. A cochain map is sent to the map whose component at i is its original component at i+n.

Source: Mathlib, [`CochainComplex.shiftFunctor`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Homology/HomotopyCategory/Shift.lean#L43 "CochainComplex.shiftFunctor").
