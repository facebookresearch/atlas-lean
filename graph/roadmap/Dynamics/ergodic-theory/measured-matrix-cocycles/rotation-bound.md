# A lower bound from rotating a stretch

Over $T(x)=x+\alpha$ on $\mathbb R/\mathbb Z$ with Haar probability and $\alpha$ irrational, stretch the two axes by reciprocal factors after rotating through $2\pi x$. Individual vectors need not stay near the expanding axis. Nevertheless a calculation at a single complex parameter gives a strictly positive lower bound for the top rate whenever the stretch is not an isometry.

## Expansion

- Fix $c>0$, $H=\operatorname{diag}(c,c^{-1})$, and $M(x)=HR_{2\pi x}$ with $R_\theta$ the counterclockwise rotation by $\theta$. Irrational rotation is ergodic, and $M$ and its inverse are bounded. Thus the top rate is constant a.e. and equals the limit of the normalised spatial means of $\log\|P_n\|_2$ (Euclidean operator norm).
- On the unit circle put $z=e^{i\theta}$. The entries of $B(z)=zR_\theta$ extend polynomially: its first column is $((z^2+1)/2,(z^2-1)/(2i))^{\mathsf T}$ and its second column is the first rotated by a quarter turn. With $q=e^{2\pi i\alpha}$, define $F_n(z)=HB(q^{n-1}z)\cdots HB(z)$. Its boundary values differ from the real orbit products only by a scalar of modulus one.
- At zero $B(0)=\tfrac12\begin{pmatrix}1&-i\\ i&1\end{pmatrix}$. Thus $HB(0)$ has rank one and trace $t=(c+c^{-1})/2$. For a unit eigenvector $w$ of eigenvalue $t$, the scalar polynomial $p_n(z)=w^*F_n(z)w$ satisfies $p_n(0)=t^n$ and $|p_n(z)|\le\|F_n(z)\|_2$.
- The circle mean of $\log|p_n|$ is at least $n\log t$ by Jensen's formula (boundary zeros have integrable logarithms). After division by $n$ the norm-growth limit gives Herman's bound $\lambda_{\rm top}\ge\log t$. The determinant is one, hence the other rate, counted with multiplicity, is $-\lambda_{\rm top}$. For $c=1$ all products are rotations and both rates are zero.
- Prove that for $c\in\mathbb C$, a real number $R$ and $F\colon\mathbb C\to\mathbb C$ analytic on a neighbourhood of the closed disc $|z-c|\le|R|$ with $F(c)\ne0$, $\log|F(c)|\le\frac1{2\pi}\int_0^{2\pi}\log|F(c+Re^{i\theta})|\,d\theta$ ([Jensen's inequality for the logarithm of an analytic function](../../../Analysis/complex-analysis/entire-functions/value-distribution-and-zeros/log-norm-le-circle-average-log-norm.md)).

## Depends on

- [Norm growth of measured products](norm-growth.md)
- [Lyapunov rates counted with multiplicity](lyapunov-flags.md)

## Proof depends on

- [Jensen's circle mean formula](../../../Analysis/complex-analysis/entire-functions/value-distribution-and-zeros/jensen-formula.md)
- [Jensen's inequality for the logarithm of an analytic function](../../../Analysis/complex-analysis/entire-functions/value-distribution-and-zeros/log-norm-le-circle-average-log-norm.md)

## Sources

- F. Paulin, [*Introduction à la théorie ergodique et aux systèmes dynamiques topologiques et différentiables*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_TheoErgSysDynM2.pdf), preliminary 2026–27 course, Exercise E.21, p. 70, solution p. 79 (polynomial extension and its rank-one value).
- Université Paris-Saclay, M2 AAG/MdA, [ergodic theory TD 2](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/TD2_TheoErg2024_en.pdf), 2024–25, Exercise 6, pp. 1–2. This version uses angles in radians and takes $c>1$.
