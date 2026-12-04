# Bounded idempotent and range-projection phase compressions have the same index

Let D be invertible self-adjoint with compact resolvent on a complex Hilbert space. Let Γ be a bounded self-adjoint involution preserving DomD with DΓ=−ΓD there, and let E∈A_D be idempotent with EΓ=ΓE. Let p be its same-range projection and F=sign(D). Put $H_\pm=\ker(\Gamma\mp I)$. On the same graded Hilbert range S=ranE=ranp,

$$EF_+E-pF_+p=(E-p)[F,p]|_{S_+}.$$

The difference is compact. Both bounded compressions are Fredholm and have equal index.

## Proof sketch

For x∈S, Ex=px=x and (E−p)p=0, so the algebraic difference is (E−p)[F,p]x. The graph phase-commutator theorem makes it compact. The orthogonal phase theorem gives Fredholm pF_+p. Atkinson gives the other Fredholm map and all members of their compact segment; the continuous-path index theorem gives equality. The two maps already have the same domain and target Hilbert spaces.

## Depends on

- [A graph-algebra idempotent has a same-range orthogonal projection](graph-idempotent-range-projection.md)
- [An orthogonal phase compression has the unbounded graph-domain index](orthogonal-phase-compression-index-comparison.md)

## Proof depends on

- [Graph commutators give compact phase commutators](graph-phase-commutator-compactness.md)
- [Atkinson's compact-parametrix characterization](../../../compact-and-fredholm/atkinson-compact-parametrix.md)
- [Fredholm index is constant along a globally continuous path](../../../compact-and-fredholm/homotopy-invariance-of-the-fredholm-index/index-eq-of-continuous-path.md)

## Sources

- Bruce Blackadar, Operator Algebras, Encyclopaedia of Mathematical Sciences122, Springer, 2006, corrected author copy — [source edition](https://bruceblackadar.com/Mathematics/Cycr.pdf), Compact-parametrix/index path arguments I.8.3.6–8, pp.40–41.
- Bruce Blackadar, K-Theory for Operator Algebras, second edition, Cambridge University Press, 1998, corrected author copy — [source edition](https://bruceblackadar.com/Mathematics/book6.pdf), Same-range relations in Proposition4.6.2, p.23; the compression identity is the displayed calculation.
