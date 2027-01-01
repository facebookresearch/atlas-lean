# Commutator of Lie derivatives

Let $n \ge 1$ be an integer, let $O \subseteq \mathbb R^n$ be open, and let
$f,h : O \to \mathbb R^n$ and $\psi : O \to \mathbb R$ be smooth.
For a vector field $v$ on $O$, the Lie derivative of $\psi$ along $v$ is
$L_v\psi(x) = D\psi(x)v(x)$, where $D$ denotes the differential.
Use the bracket $[f,h](x) = Dh(x)f(x) - Df(x)h(x)$.

On $O$ the Lie derivative along the bracket is the commutator

$$
L_{[f,h]}\psi = L_f(L_h\psi) - L_h(L_f\psi).
$$

## Depends on

- [Iterated Lie brackets of a family of vector fields](iterated-lie-brackets.md)

## Proof depends on

None.

## Sources

- E. D. Sontag, *Mathematical Control Theory: Deterministic Finite Dimensional Systems*,
  2nd ed., Texts in Applied Mathematics 6, Springer, 1998,
  <http://www.sontaglab.org/FTPDIR/sontag_mathematical_control_theory_springer98.pdf>,
  Section 4.1, p. 142, Lie derivative and Equation (4.3) (not read; unverified).
