# Lie-derivative characterization of controller coordinates

Let $n\geq1$ be an integer, let $X\subseteq\mathbb{R}^n$ be open, let $f,g:X\to\mathbb{R}^n$ be smooth vector fields, and consider $\dot x=f(x)+u\,g(x)$ with $u\in\mathbb{R}$. Let $O\subseteq X$ be open. For a smooth scalar function $\psi$ and a vector field $h$ on $O$, write $L_h\psi(x)=D\psi(x)h(x)$ and let $L_f^i$ denote $i$ successive applications of $L_f$, with $L_f^0\psi=\psi$. Write $\mathrm{ad}_f^j g$ for the [iterated Lie brackets](iterated-lie-brackets.md), using $[f,h]=Dh\,f-Df\,h$. Let $A_n\in\mathbb{R}^{n\times n}$ have entry $1$ in position $(r,r+1)$ for $1\leq r<n$ and entry $0$ elsewhere, and let $b_n=(0,\ldots,0,1)^{\mathsf T}\in\mathbb{R}^n$.

Suppose that $T=(T_1,\ldots,T_n):O\to\mathbb{R}^n$ and $\alpha,\beta:O\to\mathbb{R}$ are smooth, that $\beta(x)\ne0$ for every $x\in O$, and that

$$
DT(x)f(x)=A_nT(x)-\frac{\alpha(x)}{\beta(x)}b_n,
\qquad
DT(x)g(x)=\frac{1}{\beta(x)}b_n
$$

for every $x\in O$. Put $\varphi=T_1$. Then, for every $x\in O$,

$$
L_gL_f^i\varphi(x)=0\quad(0\leq i\leq n-2),
\qquad
L_gL_f^{n-1}\varphi(x)\ne0,
$$

where $i$ ranges over integers, and

$$
T_{i+1}=L_f^i\varphi\quad(1\leq i\leq n-1),
\qquad
\alpha=-\frac{L_f^n\varphi}{L_gL_f^{n-1}\varphi},
\qquad
\beta=\frac{1}{L_gL_f^{n-1}\varphi}
$$

on $O$, with integer $i$. Moreover,

$$
\nabla\varphi(x)\cdot\mathrm{ad}_f^j g(x)=0\quad(0\leq j\leq n-2),
\qquad
\nabla\varphi(x)\cdot\mathrm{ad}_f^{n-1}g(x)\ne0,
$$

where $j$ ranges over integers. The vectors $g(x),\mathrm{ad}_f g(x),\ldots,\mathrm{ad}_f^{n-1}g(x)$ are linearly independent, and $DT(x)$ is nonsingular.

Conversely, suppose that $g(x),\mathrm{ad}_f g(x),\ldots,\mathrm{ad}_f^{n-1}g(x)$ are linearly independent for every $x\in O$, and fix a smooth $\varphi:O\to\mathbb{R}$ satisfying the displayed conditions involving $\nabla\varphi$ for every $x\in O$. Then $L_gL_f^{n-1}\varphi$ is nowhere zero on $O$. Define $T_{i+1}=L_f^i\varphi$ for integers $i$ with $0\leq i\leq n-1$, and define $\alpha$ and $\beta$ by the displayed formulas. These maps satisfy the displayed identities for $DT(x)f(x)$ and $DT(x)g(x)$ for every $x\in O$.

## Depends on

- [Iterated Lie brackets of a family of vector fields](iterated-lie-brackets.md)

## Proof depends on

- [Nonvanishing mixed Lie derivatives](nonvanishing-mixed-lie-derivatives.md)
- [Independence from mixed Lie derivatives](independence-from-mixed-lie-derivatives.md)

## Expansion

- Prove that the identities for $DT(x)f(x)$ imply $L_fT_i=T_{i+1}$ on $O$ for integers $i$ with $1\leq i<n$ (Sontag, 1998, Section 5.3, proof of Proposition 5.3.9, p. 203).
- Prove that the identities for $DT(x)f(x)$ imply $L_fT_n=-\alpha/\beta$ on $O$ (Sontag, 1998, Section 5.3, proof of Proposition 5.3.9, p. 203).
- Prove that the identities for $DT(x)g(x)$ imply $L_gT_i=0$ on $O$ for integers $i$ with $1\leq i<n$ (Sontag, 1998, Section 5.3, proof of Proposition 5.3.9, p. 203).
- Prove that the identities for $DT(x)g(x)$ imply $L_gT_n=1/\beta$ on $O$ (Sontag, 1998, Section 5.3, proof of Proposition 5.3.9, p. 203).
- Prove that both implications hold for $n=1$ (stated without proof in Sontag, 1998, Section 5.3, Proposition 5.3.9, pp. 202–203).

## Sources

E. D. Sontag, *Mathematical Control Theory: Deterministic Finite Dimensional Systems*, 2nd ed., Texts in Applied Mathematics 6, Springer, 1998, <http://www.sontaglab.org/FTPDIR/sontag_mathematical_control_theory_springer98.pdf>: Section 5.3, Proposition 5.3.9, pp. 202–203, Equations (5.23)–(5.27); Equations (5.15)–(5.16), p. 200; controller form (5.3), p. 199; Section 4.1, p. 142, for the Lie derivative.
