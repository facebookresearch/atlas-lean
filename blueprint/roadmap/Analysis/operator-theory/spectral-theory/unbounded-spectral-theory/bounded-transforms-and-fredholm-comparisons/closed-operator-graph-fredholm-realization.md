# The graph-Hilbert realization of a closed Fredholm operator

For complex Hilbert spaces H_0,H_1 and a densely defined closed complex-linear $T:H_0\supset\operatorname{Dom}(T)\to H_1$, use its actual closed graph $G_T=\{(x,Tx):x\in\operatorname{Dom}(T)\}$ with the inherited l2 Hilbert norm. The coordinate maps $J_T(x,Tx)=x$ and $T_g(x,Tx)=Tx$ are bounded with norm at most1. The graph-domain Fredholm convention is: T is Fredholm when the bounded map $T_g:G_T\to H_1$ is Fredholm, and for such T define $\operatorname{ind}T=\operatorname{ind}T_g$.
Equivalently T has closed range, finite-dimensional kernel and finite-dimensional cokernel; the index is their dimension difference.

## Construction

Reuse the literal l2 closed-graph submodule and its closedness theorem. It is a Hilbert space, and both coordinate bounds follow directly from the l2 norm. The coordinate realization has the same range as T, while its kernel is {(x,0):x∈kerT}. The bounded Hilbert Fredholm definition therefore gives exactly the displayed convention and dimension formula.

## Depends on

- [Closed Graph Submodule](../../../../not-yet-classified/closed-graph-transform/closed-graph-submodule.md)
- [Atkinson's compact-parametrix characterization](../../../compact-and-fredholm/atkinson-compact-parametrix.md)

## Proof depends on

- [Closed Graph Submodule is Closed](../../../../not-yet-classified/closed-graph-transform/closed-graph-submodule-is-closed.md)
- [Adjoints and double adjoints of a closed operator](../closed-operator-adjoint-domain.md)

## Sources

- Gerald Teschl, Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators, Graduate Studies in Mathematics99, AMS, 2009, author edition dated12February2009 — [source edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe.pdf), Closed graph and graph Hilbert norm, section2.2, p.64.
- Bruce Blackadar, Operator Algebras, Encyclopaedia of Mathematical Sciences122, Springer, 2006, corrected author copy — [source edition](https://bruceblackadar.com/Mathematics/Cycr.pdf), Closed graphs, I.7.2, pp.30–31; bounded Hilbert Fredholm definition and kernel/cokernel formula, I.8.3.1–2, p.39. The graph-coordinate realization is the explicit deduction.
