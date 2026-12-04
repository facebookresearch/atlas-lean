# Killing independent cohomology classes

Let $M^0=\mathbb Q$, let $n\geq1$, and let $c_j\in Z^{n+1}(M)$ represent linearly independent cohomology classes. Adjoin generators $w_j$ of degree $n$ with $dw_j=c_j$. Inclusion preserves $H^r$ for $r\leq n$, and its kernel on $H^{n+1}(M)$ is exactly the span of the $[c_j]$. If those classes are a basis of the kernel of $H^{n+1}(f)$, the map extends by choosing primitives in the target.

## Proof sketch

A new degree-n cocycle has form a+Σλ_jw_j. Its differential equation forces all λ_j to vanish modulo old boundaries by independence of the classes. An old degree-(n+1) cocycle becomes a boundary precisely when its class is a combination of the prescribed classes. Target primitives give the extension.

## Depends on

- [Linear extensions by positive generators](../algebra-and-generators/linear-cochain-algebra-extension.md)
- [Maps of commutative cochain algebras](../algebra-and-generators/commutative-cochain-algebra-map.md)

## Proof depends on

- [Extending a map over new generators](../algebra-and-generators/linear-extension-map-obstruction.md)
- [Every vector space has a basis](../../../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/existence-of-bases/exists-basis.md)

## Sources

- Dennis Sullivan, Infinitesimal computations in topology, Publications Mathématiques de l’IHÉS 47 (1977), 269–331. — [source edition](https://www.numdam.org/item/PMIHES_1977__47__269_0.pdf), §5, kernel killing in degree k+2, pp. 288–289.
