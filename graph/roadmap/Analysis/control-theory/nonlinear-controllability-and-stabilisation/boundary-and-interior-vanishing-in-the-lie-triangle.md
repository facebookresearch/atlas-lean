# Boundary and interior vanishing in the Lie triangle

Let $n \ge 1$ and $\ell \ge 0$ be integers. On an open set $O \subseteq \mathbb R^n$,
let $f,g : O \to \mathbb R^n$ be smooth vector fields and $\varphi : O \to \mathbb R$
a smooth function. Write $L_h\psi = D\psi\,h$ and $[f,h] = Dh\,f - Df\,h$.
Let $L_f^i$ denote $i$ iterations of $L_f$, with $L_f^0$ the identity.
Define $\mathrm{ad}_f^0 g = g$ and $\mathrm{ad}_f^{j+1}g = [f,\mathrm{ad}_f^j g]$.

For nonnegative integers $i,j$, put $A_{i,j} = L_{\mathrm{ad}_f^j g}L_f^i\varphi$.
The following three conditions are equivalent. Each equality is an identity on $O$.

1. $A_{i,0} = L_g L_f^i\varphi = 0$ for every $i \le \ell$.
2. $A_{0,j} = L_{\mathrm{ad}_f^j g}\varphi = 0$ for every $j \le \ell$.
3. $A_{i,j} = 0$ whenever $i+j \le \ell$.

Under any of these conditions the next diagonal satisfies

$$
A_{0,\ell+1} = (-1)^i A_{i,j} \qquad (i+j = \ell+1)
$$

on $O$. For $\ell = 0$ the common hypothesis is $L_g\varphi = 0$ on $O$.

## Depends on

- [Iterated Lie brackets of a family of vector fields](iterated-lie-brackets.md)

## Proof depends on

- [Triangular recursion for iterated Lie derivatives](triangular-recursion-for-iterated-lie-derivatives.md)

## Sources

- E. D. Sontag, *Mathematical Control Theory: Deterministic Finite Dimensional Systems*,
  2nd ed., Texts in Applied Mathematics 6, Springer, 1998,
  <http://www.sontaglab.org/FTPDIR/sontag_mathematical_control_theory_springer98.pdf>,
  Section 4.1, p. 142, for the Lie derivative, and Section 5.3, Lemma 5.3.6, pp. 200–201,
  including Equation (5.19) and its proof in Equations (5.20)–(5.22) (not read; unverified).
