# Idempotent and orthogonal compressions differ boundedly on the same domain

Let E∈A_D be idempotent and let p be its preceding same-range projection. Put S=ranE=ranp. The two compressions on the common dense domain S∩DomD satisfy

$$T_E x=EDx, T_p x=pDx, T_E=T_p+W, W=(E-p)[D,p]|_S.$$

Thus W:S→S is bounded and T_E is closed because T_p is the self-adjoint orthogonal compression. If D is odd for Γ and E commutes with Γ, the equality restricts to the graded maps S_+→S_- with their exact common domains.

## Proof sketch

The same-range theorem gives both domain equalities. Let N=E−p. Then Np=0 and N maps H into S. For x∈S∩DomD, NDx=N[D,p]x since px=x. This gives the bounded perturbation formula and its full range. The orthogonal block theorem gives closed T_p; bounded perturbation gives closed T_E. The domain is dense because E is bounded and DomD is dense. All grading relations follow from even E,p and odd D.

## Depends on

- [A graph-algebra idempotent has a same-range orthogonal projection](graph-idempotent-range-projection.md)
- [Orthogonal block compression preserves the literal self-adjoint domain](orthogonal-self-adjoint-block-compression.md)

## Proof depends on

## Sources

- Bruce Blackadar, K-Theory for Operator Algebras, second edition, Cambridge University Press, 1998, corrected author copy — [source edition](https://bruceblackadar.com/Mathematics/book6.pdf), Proposition4.6.2 range relations, p.23.
- Gerald Teschl, Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators, Graduate Studies in Mathematics99, AMS, 2009, author edition dated12February2009 — [source edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe.pdf), Closed graph and bounded perturbation, p.64; the commutator equality is the explicit domain calculation.
