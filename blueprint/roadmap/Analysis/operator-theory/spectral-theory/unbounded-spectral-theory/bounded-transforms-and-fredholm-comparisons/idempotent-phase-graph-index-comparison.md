# An arbitrary graph-algebra idempotent has the unbounded phase-compression index

Let D be invertible self-adjoint with compact resolvent on a complex Hilbert space, with a bounded self-adjoint involution Γ preserving DomD and satisfying DΓ=−ΓD there. Put $H_\pm=\ker(\Gamma\mp I)$. Let E∈A_D be idempotent and commute with Γ. Then

$$D_{E,+}:E(\operatorname{Dom}(D)\cap H_+)\to EH_-, x\mapsto EDx$$

is closed Fredholm in the graph convention and

$$\operatorname{ind}D_{E,+}=\operatorname{ind}(E\operatorname{sign}(D)_+E:EH_+\to EH_-).$$

E is not required to be self-adjoint.

## Proof sketch

Let p be the same-range projection. Its compressed operator D_p is self-adjoint with compact resolvent, so its graded graph inclusion is compact. The idempotent-domain lemma writes D_E,+ as a bounded perturbation of D_p,+ on the same domain and Hilbert range. The compact-graph perturbation theorem preserves its index. The orthogonal phase theorem identifies the D_p,+ index with that of pF_+p, and the bounded same-range phase lemma identifies this with EF_+E. Every domain is the displayed image of the original domain; no residue cochain is moved to p.

## Depends on

- [A graph-algebra idempotent has a same-range orthogonal projection](graph-idempotent-range-projection.md)
- [The graph-Hilbert realization of a closed Fredholm operator](closed-operator-graph-fredholm-realization.md)

## Proof depends on

- [Compact graph inclusion is equivalent to compact self-adjoint resolvent](compact-graph-embedding-resolvent-comparison.md)
- [A bounded perturbation has the same index when the graph inclusion is compact](compact-graph-bounded-perturbation-index.md)
- [Idempotent and orthogonal compressions differ boundedly on the same domain](idempotent-domain-compression-comparison.md)
- [Bounded idempotent and range-projection phase compressions have the same index](idempotent-bounded-phase-compression-comparison.md)
- [An orthogonal phase compression has the unbounded graph-domain index](orthogonal-phase-compression-index-comparison.md)

## Sources

- Bruce Blackadar, K-Theory for Operator Algebras, second edition, Cambridge University Press, 1998, corrected author copy — [source edition](https://bruceblackadar.com/Mathematics/book6.pdf), Proposition4.6.2, p.23; explicit same-range reduction.
- Bruce Blackadar, Operator Algebras, Encyclopaedia of Mathematical Sciences122, Springer, 2006, corrected author copy — [source edition](https://bruceblackadar.com/Mathematics/Cycr.pdf), I.8.3.1–8, pp.39–41; compact graph/path index application.
- Gerald Teschl, Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators, Graduate Studies in Mathematics99, AMS, 2009, author edition dated12February2009 — [source edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe.pdf), Graph norm and exact spectral/Kato domains, pp.64,90–94,135.
