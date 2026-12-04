# A bounded perturbation has the same index when the graph inclusion is compact

For complex Hilbert spaces H_0,H_1, let T:H_0⊃DomT→H_1 be densely defined closed and Fredholm in the l2 graph-domain convention, with compact inclusion J:G_T→H_0. For any bounded W:H_0→H_1, the closed operator T+W on exactly DomT is Fredholm and

$$\operatorname{ind}(T+W)=\operatorname{ind}T.$$

No symmetry of W is required.

## Proof sketch

On the fixed Hilbert graph G_T the bounded maps T_g+tWJ form a compact-perturbation path of Fredholm maps. Atkinson and the native continuous-path index theorem give a constant index; the Hilbert bounded-inverse/orthogonal-kernel factor supplies its actual strictness and complementedness conditions. Closedness of T+W follows from closedness of T and boundedness of W. The two graph norms on their common domain are equivalent, so the identity of the domain induces a continuous graph isomorphism. The endpoint bounded graph realization therefore has exactly the index of T+W.

## Depends on

- [The graph-Hilbert realization of a closed Fredholm operator](closed-operator-graph-fredholm-realization.md)
- [Atkinson's compact-parametrix characterization](../../../compact-and-fredholm/atkinson-compact-parametrix.md)

## Proof depends on

- [Fredholm index is constant along a globally continuous path](../../../compact-and-fredholm/homotopy-invariance-of-the-fredholm-index/index-eq-of-continuous-path.md)
- [Bounded inverse theorem](../../../bounded-operators/bounded-inverse-theorem.md)

## Sources

- Gerald Teschl, Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators, Graduate Studies in Mathematics99, AMS, 2009, author edition dated12February2009 — [source edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe.pdf), Closedness and graph norm, p.64; the two norm bounds follow from the bounded perturbation.
- Bruce Blackadar, Operator Algebras, Encyclopaedia of Mathematical Sciences122, Springer, 2006, corrected author copy — [source edition](https://bruceblackadar.com/Mathematics/Cycr.pdf), I.8.3.1–2 and compact-parametrix/index path proofs I.8.3.6–8, pp.39–41; the rectangular graph application uses the stated factorizations.
