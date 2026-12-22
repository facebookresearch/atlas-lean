# Subobject classifier data

A subobject classifier consists of a monomorphism $t:T\to\Omega$, an arrow $u_U:U\to T$ for every object $U$, and for each monomorphism $m:U\to X$ an arrow $c_m:X\to\Omega$. The square with sides $m,t$ and horizontal maps $u_U,c_m$ must be a pullback. If any $v:U\to T$ and $c:X\to\Omega$ give such a pullback for $m$, then $c=c_m$.

## Idea

For sets the two truth values suffice: an element maps to true precisely when it belongs to the subset. The inverse image of true then recovers the subset, illustrating why a pullback appears in the classifier data.

## Statements

- [Subobject classifier data: definition](statement.md) (`CategoryTheory.Subobject.Classifier`)
