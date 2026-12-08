# Ancilla stabilization for the diamond norm

For a complex linear map $\Phi:B(X)\to B(Y)$ between nonzero finite-dimensional complex
Hilbert spaces X,Y and every finite-dimensional ancilla Z,
$\|\Phi\otimes\operatorname{id}_{B(Z)}\|_{1\to1}\le\|\Phi\|_\diamond$. Equality holds
whenever $\dim Z\ge\dim X$.

## Proof sketch

Lemma 3.45 uses Schmidt decompositions to replace rank-one test operators on X tensor Z
by tests on X tensor X. The reverse inequality for a sufficiently large ancilla follows
by an isometric embedding of X into Z.

## Depends on

- [Diamond norm of a finite-dimensional linear map](diamond-norm.md)
- [Induced trace norm of a finite-dimensional linear map](induced-trace-norm.md)

## Proof depends on

- [Schmidt decomposition](../../../quantum-foundations/schmidt-decomposition.md)

## Sources

- John Watrous, The Theory of Quantum Information, Cambridge University Press, 2018, author copy — [checked edition](https://cs.uwaterloo.ca/~watrous/TQI/TQI.pdf), Lemma 3.45 and Theorem 3.46, printed pp. 171–173.
