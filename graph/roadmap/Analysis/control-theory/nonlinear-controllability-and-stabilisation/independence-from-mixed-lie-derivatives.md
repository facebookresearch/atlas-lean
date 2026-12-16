# Independence from mixed Lie derivatives

Let $n\geq1$ be an integer, let $O \subseteq \mathbb{R}^n$ be open, let $\varphi : O \to \mathbb{R}$ be smooth, let $f,g : O \to \mathbb{R}^n$ be smooth vector fields, and let $\ell$ be a nonnegative integer. For a smooth scalar function $\psi$ and a vector field $h$ on $O$, write $L_h\psi(x)=D\psi(x)h(x)$ and let $L_f^i$ denote $i$ successive applications of $L_f$, with $L_f^0\psi=\psi$. Write $\mathrm{ad}_f^j g$ for the [iterated Lie brackets](iterated-lie-brackets.md), using $[f,h]=Dh\,f-Df\,h$.

Assume that, for every $x\in O$ and all nonnegative integers $i,j$,

$$
L_{\mathrm{ad}_f^j g}L_f^i\varphi(x)=0\quad\text{if }i+j\leq\ell,
$$

and

$$
L_{\mathrm{ad}_f^j g}L_f^i\varphi(x)\ne0\quad\text{if }i+j=\ell+1.
$$

For each $x\in O$, the $\ell+2$ vectors

$$
g(x),\ \mathrm{ad}_f g(x),\ \ldots,\ \mathrm{ad}_f^{\ell+1}g(x)
$$

are linearly independent. The $\ell+2$ gradient row vectors

$$
\nabla\varphi(x),\ \nabla L_f\varphi(x),\ \ldots,\ \nabla L_f^{\ell+1}\varphi(x)
$$

are also linearly independent.

## Depends on

- [Iterated Lie brackets of a family of vector fields](iterated-lie-brackets.md)

## Proof depends on

- [Nonvanishing mixed Lie derivatives](nonvanishing-mixed-lie-derivatives.md)

## Sources

E. D. Sontag, *Mathematical Control Theory: Deterministic Finite Dimensional Systems*, 2nd ed., Texts in Applied Mathematics 6, Springer, 1998, <http://www.sontaglab.org/FTPDIR/sontag_mathematical_control_theory_springer98.pdf>: Section 5.3, Corollary 5.3.8 and its proof, p. 202; Section 4.1, p. 142, for the Lie derivative.
