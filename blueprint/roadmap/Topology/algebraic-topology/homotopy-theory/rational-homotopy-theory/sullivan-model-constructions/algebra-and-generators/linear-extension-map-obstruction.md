# Extending a map over new generators

Given $f:M\to A$ and an extension $M\otimes\Lambda W$ with $d(w)=c(w)$, extensions of $f$ as a cochain-algebra map correspond to linear maps $a:W\to A^n$ with $d_Aa=f c$. Such an extension exists exactly when every $f(c(w))$ represents zero in $H^{n+1}(A)$.

## Proof sketch

Send a⊗w₁⋯w_r to f(a)a(w₁)⋯a(w_r). Graded commutativity in the target verifies the Koszul tensor relation, so this is the unique graded-algebra extension. It commutes with the differential exactly when d_Aa=f c. Choose primitives on a basis and extend linearly.

## Depends on

- [Linear extensions by positive generators](linear-cochain-algebra-extension.md)
- [Maps of commutative cochain algebras](commutative-cochain-algebra-map.md)
- [Free graded-commutative extensions over an algebra](free-graded-algebra-extension.md)

## Proof depends on

- [Maps from a free graded-commutative algebra](free-graded-algebra-map-extension.md)
- [Every vector space has a basis](../../../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/existence-of-bases/exists-basis.md)

## Sources

- Dennis Sullivan, Infinitesimal computations in topology, Publications Mathématiques de l’IHÉS 47 (1977), 269–331. — [source edition](https://www.numdam.org/item/PMIHES_1977__47__269_0.pdf), Proposition 3.1, p. 283; ordinary-coefficient construction, p. 289.
