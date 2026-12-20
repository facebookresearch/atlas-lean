# Subobject classifier data: definition

A subobject classifier consists of a monomorphism $t:T\to\Omega$, an arrow $u_U:U\to T$ for every object $U$, and for each monomorphism $m:U\to X$ an arrow $c_m:X\to\Omega$. The square with sides $m,t$ and horizontal maps $u_U,c_m$ must be a pullback. If any $v:U\to T$ and $c:X\to\Omega$ give such a pullback for $m$, then $c=c_m$.

Source: Mathlib, [`CategoryTheory.Subobject.Classifier`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Subobject/Classifier/Defs.lean#L79 "CategoryTheory.Subobject.Classifier").
