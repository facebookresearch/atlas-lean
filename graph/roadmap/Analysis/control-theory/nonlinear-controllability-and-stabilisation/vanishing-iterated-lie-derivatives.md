# Vanishing iterated Lie derivatives

Let $n\geq1$ be an integer, let $O \subseteq \mathbb{R}^n$ be open, let $\varphi : O \to \mathbb{R}$ be smooth, let $f,g : O \to \mathbb{R}^n$ be smooth vector fields, and let $\ell$ be a nonnegative integer. For a smooth scalar function $\psi$ and a vector field $h$ on $O$, write $L_h\psi(x)=D\psi(x)h(x)$ and let $L_f^i$ denote $i$ successive applications of $L_f$, with $L_f^0\psi=\psi$. Write $\mathrm{ad}_f^j g$ for the [iterated Lie brackets](iterated-lie-brackets.md), using $[f,h]=Dh\,f-Df\,h$.

The following conditions are equivalent:

1. $L_gL_f^i\varphi=0$ on $O$ for every integer $i$ with $0\leq i\leq\ell$.
2. $L_{\mathrm{ad}_f^j g}\varphi=0$ on $O$ for every integer $j$ with $0\leq j\leq\ell$.
3. $L_{\mathrm{ad}_f^j g}L_f^i\varphi=0$ on $O$ for all nonnegative integers $i,j$ with $i+j\leq\ell$.

If these conditions hold, then, for all nonnegative integers $i,j$ with $i+j=\ell+1$,

$$
L_{\mathrm{ad}_f^{\ell+1}g}\varphi=(-1)^iL_{\mathrm{ad}_f^j g}L_f^i\varphi
$$

on $O$.

## Depends on

- [Iterated Lie brackets of a family of vector fields](iterated-lie-brackets.md)

## Proof depends on

None.

## Expansion

- Prove that $L_{[f,h]}=L_fL_h-L_hL_f$ for smooth vector fields $f,h$ on $O$ (Sontag, 1998, Section 4.1, Equation (4.3), p. 142).
- Prove that $L_{\mathrm{ad}_f^{j+1}g}L_f^i\varphi=L_f(L_{\mathrm{ad}_f^j g}L_f^i\varphi)-L_{\mathrm{ad}_f^j g}L_f^{i+1}\varphi$ for all nonnegative integers $i,j$ (Sontag, 1998, Section 5.3, proof of Lemma 5.3.6, Equation (5.20), p. 201).
- Prove that $L_{\mathrm{ad}_f^j g}L_f^i\varphi=0$ on $O$ implies $L_{\mathrm{ad}_f^{j+1}g}L_f^i\varphi=-L_{\mathrm{ad}_f^j g}L_f^{i+1}\varphi$ on $O$ for nonnegative integers $i,j$ (Sontag, 1998, Section 5.3, proof of Lemma 5.3.6, Equation (5.21), p. 201).

## Sources

E. D. Sontag, *Mathematical Control Theory: Deterministic Finite Dimensional Systems*, 2nd ed., Texts in Applied Mathematics 6, Springer, 1998, <http://www.sontaglab.org/FTPDIR/sontag_mathematical_control_theory_springer98.pdf>: Section 5.3, Lemma 5.3.6, pp. 200–201, including Equation (5.19) and its proof in Equations (5.20)–(5.22); Section 4.1, p. 142, for the Lie derivative.
