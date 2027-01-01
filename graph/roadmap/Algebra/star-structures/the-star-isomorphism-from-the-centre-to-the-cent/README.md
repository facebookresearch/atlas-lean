# The star isomorphism from the centre to the centroid

Let $A$ be a unital, possibly nonassociative semiring with an additive, product-reversing involution $x\mapsto x^*$. Its centre consists of the elements that commute with every element of $A$ and associate with every pair of elements in all three positions. Its centroid consists of the zero-preserving additive maps $T:A\to A$ satisfying $T(xy)=T(x)y=xT(y)$ for all $x,y\in A$, with star given by $(T^*)(x)=(T(x^*))^*$. The centre and the centroid are isomorphic as semirings with star: a central element $z$ maps to $x\mapsto zx$, and the inverse sends $T$ to $T(1)$.

## Idea

The inverse evaluates a centroid map at one. Taking one factor equal to the unit in the defining identities determines every other value of the map.

## Statements

- [The star isomorphism from the centre to the centroid](statement.md) (`CentroidHom.starCenterIsoCentroid`)
