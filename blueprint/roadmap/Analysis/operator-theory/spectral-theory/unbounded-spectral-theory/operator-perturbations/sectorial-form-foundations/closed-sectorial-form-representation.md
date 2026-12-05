# Representation of a closed sectorial form

Every densely defined closed sectorial t on complex Hilbert H determines a unique m-sectorial T with D(T)⊂Q and t[u,v]=⟨u,Tv⟩ for all u∈Q,v∈D(T). D(T) is dense in Q for its form norm. Moreover v∈Q belongs to D(T) exactly when some f∈H satisfies t[u,v]=⟨u,f⟩ for every u∈Q, and then Tv=f.

## Proof sketch

If H=0, the form domain Q=0 and the unique zero-space operator gives the representation, core and uniqueness claims directly. Assume H is nonzero. Set s=1-gamma and represent t+s⟨,⟩ on Q by B, whose real diagonal equals ||u||_Q². Coercivity makes B invertible. With j:Q→H, put C=B^-1j* and R=jC. Density of j makes j* injective, while injectivity of j makes ran j* dense in Q. Hence R is injective, with range dense in both Q and H. Define T=R^-1-s on ran R; inverse graphs and the bounded shift give closedness. The identity Bv=j*(f+sv) proves the representation and domain criterion. The same construction for t-gamma+z⟨,⟩, Re z>0, proves m-accretive surjectivity, and the H coercive bound gives its inverse norm. The dense Q range gives the form core. Any other representing m-sectorial operator has numerical range in the same t sector. The general m-sectorial exterior theorem therefore supplies its inverse at gamma-1, even if its original m-accretive witness used a different vertex. The representation identity identifies that inverse with R, proving uniqueness.

## Depends on

- [Closed sectorial forms](closed-sectorial-form.md)
- [M-sectorial Hilbert-space operators](m-sectorial-hilbert-operator.md)

## Proof depends on

- [Closedness is completeness of the form space](closed-sectorial-form-hilbert-space.md)
- [A sectorial form is bounded in its form norm](bounded-form-on-its-form-space.md)
- [Right-operator representation of a bounded sesquilinear form](bounded-form-right-operator-representation.md)
- [A coercive bounded Hilbert operator is invertible](complex-coercive-bounded-operator-inverse.md)
- [Adjoint of a bounded operator between Hilbert spaces](../../../../bounded-operators/hilbert-adjoint-operator.md)
- [Exterior-sector resolvents of every m-sectorial operator](m-sectorial-exterior-sector-resolvent.md)
- [Double orthogonal complement is the closed linear subspace](../../../../../hilbert-spaces/inner-product-spaces-and-their-completions/double-orthogonal-complement-closure.md)

## Sources

- Tosio Kato, Perturbation Theory for Linear Operators, corrected second edition (1980), Classics in Mathematics reprint, Springer, 1995, ISBN 3-540-58661-X — [source edition](https://webhomes.maths.ed.ac.uk/~v1ranick/papers/kato1.pdf), VI Theorem 2.1 and full proof (2.3)–(2.6), printed pp. 322–325.
