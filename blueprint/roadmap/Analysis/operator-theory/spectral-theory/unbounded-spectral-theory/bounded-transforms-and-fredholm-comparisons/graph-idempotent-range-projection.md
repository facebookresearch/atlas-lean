# A graph-algebra idempotent has a same-range orthogonal projection

For an idempotent E∈A_D put z=I+(E−E*)(E*−E), $r=z^{-1}$ and p=EE*r. Then p∈A_D is an orthogonal projection, Ep=p, pE=E and ranE=ranp. Thus both idempotents preserve DomD and

$$E\operatorname{Dom}(D)=p\operatorname{Dom}(D)=\operatorname{Dom}(D)\cap\operatorname{ran}E.$$

If E commutes with a bounded grading Γ, so do z,r,p.

## Proof sketch

The graph algebra is star closed, and z≥I is positive; apply the preceding graph inverse lemma. Idempotency gives zE=Ez=EE*E and the adjoint commutations. The explicit Blackadar computation yields p=p*=p² with Ep=p and pE=E. The range relations give the same closed range, and domain preservation gives both displayed domain equalities. Grading commutation is preserved by products, adjoints and the inverse equations.

## Depends on

- [The bounded-commutator graph algebra](../../../../operator-algebras/operator-k-theory/noncommutative-geometry-and-k-theory/spectral-triples/summability-and-index-pairings/bounded-commutator-banach-algebra.md)

## Proof depends on

- [Positive inverses preserve the bounded-commutator graph algebra](graph-commutator-positive-inverse.md)
- [Idempotents in a nonunital C*-algebra](../../../../not-yet-classified/unitization/exists-is-star-projection-is-conj-unitiz.md)

## Sources

- Bruce Blackadar, K-Theory for Operator Algebras, second edition, Cambridge University Press, 1998, corrected author copy — [source edition](https://bruceblackadar.com/Mathematics/book6.pdf), Proposition4.6.2 and full explicit proof, p.23; graph-domain membership is the stated positive-inverse deduction.
