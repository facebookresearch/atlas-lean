# Triangular recursion for iterated Lie derivatives

Let $n \ge 1$ be an integer and $O \subseteq \mathbb R^n$ open. Let
$f,g : O \to \mathbb R^n$ be smooth vector fields and $\varphi : O \to \mathbb R$ smooth.
Write $L_h\psi = D\psi\,h$ for the Lie derivative of a smooth function $\psi$
along a smooth field $h$, and use $[f,h] = Dh\,f - Df\,h$.
Start with $L_f^0\varphi = \varphi$ and $\mathrm{ad}_f^0 g = g$. For nonnegative integers
$i,j$, set

$$
L_f^{i+1}\varphi = L_f(L_f^i\varphi), \qquad
\mathrm{ad}_f^{j+1}g = [f,\mathrm{ad}_f^j g], \qquad
A_{i,j} = L_{\mathrm{ad}_f^j g}L_f^i\varphi .
$$

For every such $i,j$ the functions on $O$ satisfy

$$
A_{i,j+1} = L_f A_{i,j} - A_{i+1,j}.
$$

If $A_{i,j}$ vanishes identically on $O$, then $A_{i,j+1} = -A_{i+1,j}$ on $O$.

## Depends on

- [Iterated Lie brackets of a family of vector fields](iterated-lie-brackets.md)

## Proof depends on

- [Commutator of Lie derivatives](commutator-of-lie-derivatives.md)

## Sources

- E. D. Sontag, *Mathematical Control Theory: Deterministic Finite Dimensional Systems*,
  2nd ed., Texts in Applied Mathematics 6, Springer, 1998,
  <http://www.sontaglab.org/FTPDIR/sontag_mathematical_control_theory_springer98.pdf>,
  Section 4.1, p. 142, for the Lie derivative, and Section 5.3, proof of Lemma 5.3.6,
  Equations (5.20) and (5.21), p. 201 (not read; unverified).
