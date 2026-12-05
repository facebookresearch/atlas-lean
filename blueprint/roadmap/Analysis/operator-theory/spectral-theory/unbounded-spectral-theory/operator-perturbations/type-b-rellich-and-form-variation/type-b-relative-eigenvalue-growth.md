# Type(B) form-holomorphic eigenbranches satisfy a uniform relative growth bound

Let $q_z$ and $A(z)$ be a type (a)/type (B) pair on a nonzero complex Hilbert space $H$
on an open set $U\subset\mathbb C$. Let $J\subset U\cap\mathbb R$ be a compact interval,
assume $q_x$ is Hermitian for real $x$ near $J$, and take $c,C$ from compact-parameter
form-energy control on $J$. Let $I\subseteq J$ be a real subinterval, and let $Q_0$
be the complete form space at a reference point of $J$. On an open complex
neighborhood $V\subset U$ of $I$, assume $\lambda:V\to\mathbb C$ and
$\phi:V\to Q_0$ are holomorphic, with $\phi(z)\in D(A(z))$ and
$A(z)\phi(z)=\lambda(z)\phi(z)$ for all $z\in V$. For each $x\in I$ suppose
$\|\phi(x)\|_H=1$ and $\lambda(x)$ is an isolated eigenvalue of finite multiplicity.

For all $x\in I$, including crossings, $\lambda(x)$ is real, $\lambda(x)+c\ge 1$,
and $|\lambda'(x)|\le C(\lambda(x)+c)$. The constants are independent of the branch
and its finite multiplicity. No common operator domain is required.

## Proof sketch

The form norms at the fixed reference point and at $x$ are equivalent on the common
form domain, so $\phi$ is holomorphic in the norm of the form space of $q_x$ as well.
Apply the weak form Feynman–Hellmann identity at $x$ and then the uniform
derivative-form bound to $\phi(x)$. The representation identity gives the shifted
energy $E_x(\phi(x))=\lambda(x)+c$. The energy lower bound gives the positivity
estimate; the derivative-form bound gives the relative growth estimate.

## Depends on

- [Associated operator families of type(B)](../form-holomorphic-families/holomorphic-operator-family-type-b.md)
- [Closedness is completeness of the form space](../sectorial-form-foundations/closed-sectorial-form-hilbert-space.md)
- [A compact real parameter interval admits uniform shifted form-energy control](compact-parameter-form-energy-control.md)

## Proof depends on

- [Form norms on a common closed domain are equivalent](../form-holomorphic-families/common-form-norm-equivalence.md)
- [Weak form Feynman–Hellmann variation holds through crossings](type-b-weak-feynman-hellmann-through-crossings.md)
- [Representation of a closed sectorial form](../sectorial-form-foundations/closed-sectorial-form-representation.md)

## Sources

- Tosio Kato, *Perturbation Theory for Linear Operators*, corrected second edition (1980), Classics in Mathematics, Springer, 1995 — [online edition](https://webhomes.maths.ed.ac.uk/~v1ranick/papers/kato1.pdf), VII (4.54) and (4.56)–(4.57), pp. 407–408, for the isolated-eigenvalue branch estimate. At a crossing use the weak identity from II §2.3, (2.38)–(2.39) and Theorem 2.3, pp. 81–82, via VII Remark 4.18 and (4.48)–(4.50), pp. 406–407, in place of the away-from-crossing formula (4.56).
