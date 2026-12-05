# Scalar Cauchy theorem for finite cycles

Let I be a finite index set, x_i in C, and p_i a closed piecewise $C^1$ path on $[0,1]$ based at x_i. Let U be open with every path range contained in U, and m_i integers. If sum_i m_i windingNumber(p_i,w)=0 for all w outside U, then for every f:C→C holomorphic on U, sum_i m_i integral_(p_i) f=0.

## Sources

- Walter Rudin, *Real and Complex Analysis*, 3rd ed., McGraw–Hill, 1987, Theorem 10.35 (global Cauchy theorem for cycles).
- Atlas-Lean at revision 80de01e6e54dd59556ce1e37960ff140876e5524 — [source edition](https://github.com/facebookresearch/atlas-lean/blob/80de01e6e54dd59556ce1e37960ff140876e5524/MathlibExt/Analysis/Complex/CauchyHomology.lean), Complex.sum_curveIntegral_eq_zero, complete finite/integer/path/homology signature and proof, lines 164–186.
