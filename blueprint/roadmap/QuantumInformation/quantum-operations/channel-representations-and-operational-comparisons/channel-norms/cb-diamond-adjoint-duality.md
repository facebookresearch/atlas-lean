# Diamond norm and completely bounded norm of the adjoint

For a complex linear map $\Phi:B(X)\to B(Y)$ between finite-dimensional complex Hilbert
spaces, let $\Phi^*$ be its Hilbert–Schmidt adjoint:
$\operatorname{Tr}(Z^*\Phi(W))=\operatorname{Tr}((\Phi^*(Z))^*W)$. Equip B(X),B(Y) with
the operator-space structures from the operator norm. Then
$\|\Phi\|_\diamond=\|\Phi^*\|_{\mathrm{cb}}$.

## Proof sketch

At each ancilla size, trace/spectral norm duality makes the induced trace norm of Phi
tensor id equal to the induced operator norm of its adjoint. Theorem 3.46 identifies the
supremum of the trace-norm amplifications with the diamond norm; the operator-side
supremum is the definition of cb norm.

## Depends on

- [Diamond norm of a finite-dimensional linear map](diamond-norm.md)
- [Completely bounded linear maps](../../../../Analysis/operator-algebras/similarity-and-representation-problems/operator-spaces-and-von-neumann-algebras/operator-spaces/matrix-norms-and-complete-boundedness/completely-bounded-map.md)
- [Induced trace norm of a finite-dimensional linear map](induced-trace-norm.md)
- [Hilbert–Schmidt adjoints of matrix maps](hilbert-schmidt-adjoint.md)

## Proof depends on

- [Ancilla stabilization for the diamond norm](ancilla-dimension-stabilization.md)
- [Trace and operator norm duality](trace-operator-norm-duality.md)

## Sources

- John Watrous, The Theory of Quantum Information, Cambridge University Press, 2018, author copy — [checked edition](https://cs.uwaterloo.ca/~watrous/TQI/TQI.pdf), §1.1.3 trace/spectral norm duality, identity (1.182); §3.3.2 proof of Theorem 3.39 and Theorem 3.46.
- Gilles Pisier, Grothendieck’s Theorem, past and present, Bulletin of the AMS 49 (2012), 237–323, DOI 10.1090/S0273-0979-2011-01348-9; arXiv:1101.4195 1101.4195v3 fixed author version — [checked edition](https://arxiv.org/pdf/1101.4195v3), Definition 13.2 and equation (13.10).
