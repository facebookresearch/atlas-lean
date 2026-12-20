# The star isomorphism from the centre to the centroid

Let $A$ be a unital, possibly nonassociative semiring with an additive, product-reversing involution $x\mapsto x^*$. Its centre consists of the elements that commute with every element of $A$ and associate with every pair of elements in all three positions. Its centroid consists of the zero-preserving additive maps $T:A\to A$ satisfying $T(xy)=T(x)y=xT(y)$ for all $x,y\in A$, with star given by $(T^*)(x)=(T(x^*))^*$. The centre and the centroid are isomorphic as semirings with star: a central element $z$ maps to $x\mapsto zx$, and the inverse sends $T$ to $T(1)$.

Source: Mathlib, [CentroidHom.starCenterIsoCentroid](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Star/CentroidHom.lean#L121 "CentroidHom.starCenterIsoCentroid").
