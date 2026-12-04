# An orthogonal phase compression has the unbounded graph-domain index

Let D be invertible self-adjoint with compact resolvent on a complex Hilbert space. Let Γ be a bounded self-adjoint involution preserving Dom(D), with DΓ=−ΓD there, and put $H_\pm=\ker(\Gamma\mp I)$. Let P be an orthogonal projection commuting with Γ, preserving DomD and having bounded [D,P]. Set F=sign(D). The closed compression

$$D_{P,+}:P\operatorname{Dom}(D)\cap H_+\to PH_-, x\mapsto PDx$$

is Fredholm in the graph-domain convention, and

$$\operatorname{ind}D_{P,+}=\operatorname{ind}\bigl(PF_+P:PH_+\to PH_-\bigr).$$

## Proof sketch

The block-compression theorem gives a self-adjoint compact-resolvent D_P on precisely PDomD. Its bounded partial inverse and finite kernel make its graded graph realization Fredholm. The graph unitary identifies its index with that of f(D_P)_+. On PH, f(D_P)=Pf(D_b)P. The difference f(D_b)−f(D) is compact by the bounded-perturbation theorem. Since D is invertible, sign(x)−f(x) on its spectrum extends over the gap by the odd linear interpolation x(1−f(ε))/ε and vanishes at infinity; hence F−f(D) is compact. Thus the two bounded compressions differ compactly. Atkinson gives Fredholmness along their compact segment, and the continuous-path index theorem gives equality. Closed Hilbert range and the bounded inverse on the orthogonal kernel complement supply the strictness/complementedness required by that native path theorem.

## Depends on

- [The graph-Hilbert realization of a closed Fredholm operator](closed-operator-graph-fredholm-realization.md)
- [Orthogonal block compression preserves the literal self-adjoint domain](orthogonal-self-adjoint-block-compression.md)
- [The bounded measurable spectral star representation](../bounded-borel-functional-calculus.md)
- [Atkinson's compact-parametrix characterization](../../../compact-and-fredholm/atkinson-compact-parametrix.md)

## Proof depends on

- [Compact-resolvent bounded transforms differ compactly under bounded perturbation](compact-resolvent-bounded-transform-perturbation.md)
- [The bounded transform gives a unitary graph realization of an odd self-adjoint operator](odd-self-adjoint-graph-bounded-transform-unitary.md)
- [A compact-resolvent operator has a gap and a bounded partial inverse](compact-resolvent-gap-and-partial-inverse.md)
- [Compactness of a vanishing-at-infinity spectral function](../compact-resolvents/compact-resolvent-c0-calculus.md)
- [Fredholm index is constant along a globally continuous path](../../../compact-and-fredholm/homotopy-invariance-of-the-fredholm-index/index-eq-of-continuous-path.md)
- [Bounded inverse theorem](../../../bounded-operators/bounded-inverse-theorem.md)

## Sources

- Ezra Getzler and András Szenes, On the Chern character of a theta-summable Fredholm module, Journal of Functional Analysis84(2)(1989),343–357, DOI10.1016/0022-1236(89)90102-x — [source edition](https://sites.northwestern.edu/getzler/files/2019/08/char.pdf), Section3, author p.11, projection block reduction; the graph/bounded phase comparison is the explicit spectral/compact-perturbation deduction.
- Bruce Blackadar, Operator Algebras, Encyclopaedia of Mathematical Sciences122, Springer, 2006, corrected author copy — [source edition](https://bruceblackadar.com/Mathematics/Cycr.pdf), I.8.3.1–2 and the compact-parametrix/index path proofs I.8.3.6–8, pp.39–41; the rectangular Hilbert application uses the two-sided parametrix and bounded-inverse argument.
- Gerald Teschl, Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators, Graduate Studies in Mathematics99, AMS, 2009, author edition dated12February2009 — [source edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe.pdf), Graph norm, p.64; Kato/resolvent, p.135; spectral product calculus, pp.90–94.
