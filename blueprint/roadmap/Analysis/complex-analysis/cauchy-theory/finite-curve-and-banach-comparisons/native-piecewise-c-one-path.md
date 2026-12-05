# The native finite subdivision predicate for a path

Let E be a real normed space and p:Path x y. Path.IsPiecewiseC1 p means there exist n:Nat and a monotone sequence s:Nat→R with s(0)=0 and s(n)=1 such that ContDiffOn R 1 p.extend (Icc(s(k),s(k+1))) for every k<n. No completeness assumption on E is required.

## Sources

- Atlas-Lean at public revision 80de01e6e54dd59556ce1e37960ff140876e5524, existing project mathematical source — [source edition](https://github.com/facebookresearch/atlas-lean/blob/80de01e6e54dd59556ce1e37960ff140876e5524/MathlibExt/Analysis/Complex/WindingNumber.lean), Path.IsPiecewiseC1, full definition, lines73–83.
