# Nonvanishing mixed Lie derivatives

Let $n\geq1$ be an integer, let $O \subseteq \mathbb{R}^n$ be open, let $\varphi : O \to \mathbb{R}$ be smooth, let $f,g : O \to \mathbb{R}^n$ be smooth vector fields, and let $\ell$ be a nonnegative integer. For a smooth scalar function $\psi$ and a vector field $h$ on $O$, write $L_h\psi(x)=D\psi(x)h(x)$ and let $L_f^i$ denote $i$ successive applications of $L_f$, with $L_f^0\psi=\psi$. Write $\mathrm{ad}_f^j g$ for the [iterated Lie brackets](iterated-lie-brackets.md), using $[f,h]=Dh\,f-Df\,h$.

The following conditions are equivalent:

1. For every $x\in O$, $L_gL_f^i\varphi(x)=0$ for all integers $i$ with $0\leq i\leq\ell$, and $L_gL_f^{\ell+1}\varphi(x)\ne0$.
2. For every $x\in O$, $L_{\mathrm{ad}_f^j g}\varphi(x)=0$ for all integers $j$ with $0\leq j\leq\ell$, and $L_{\mathrm{ad}_f^{\ell+1}g}\varphi(x)\ne0$.
3. For every $x\in O$ and all nonnegative integers $i,j$, $L_{\mathrm{ad}_f^j g}L_f^i\varphi(x)=0$ if $i+j\leq\ell$, and $L_{\mathrm{ad}_f^j g}L_f^i\varphi(x)\ne0$ if $i+j=\ell+1$.

## Depends on

- [Iterated Lie brackets of a family of vector fields](iterated-lie-brackets.md)

## Proof depends on

- [Boundary and interior vanishing in the Lie triangle](boundary-and-interior-vanishing-in-the-lie-triangle.md)

## Sources

E. D. Sontag, *Mathematical Control Theory: Deterministic Finite Dimensional Systems*, 2nd ed., Texts in Applied Mathematics 6, Springer, 1998, <http://www.sontaglab.org/FTPDIR/sontag_mathematical_control_theory_springer98.pdf>: Section 5.3, Corollary 5.3.7, p. 202, stated without proof as a consequence of Lemma 5.3.6 and Equation (5.19); Section 4.1, p. 142, for the Lie derivative.
