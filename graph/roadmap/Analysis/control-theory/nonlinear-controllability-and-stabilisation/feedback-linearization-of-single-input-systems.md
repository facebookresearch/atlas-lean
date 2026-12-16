# Feedback linearization of single-input systems

Let $X \subseteq \mathbb{R}^n$ be open, let $f, g : X \to \mathbb{R}^n$ be smooth, and consider $\dot x = f(x) + u\,g(x)$ with $u \in \mathbb{R}$. For smooth vector fields write $[X, Y] = DY\,X - DX\,Y$, $\mathrm{ad}_f^0 g = g$ and $\mathrm{ad}_f^{k+1} g = [f, \mathrm{ad}_f^k g]$. The system is **feedback linearizable about** $x_0 \in X$ if there are an open $O \ni x_0$, a diffeomorphism $T$ of $O$ onto an open subset of $\mathbb{R}^n$, smooth $\alpha, \beta : O \to \mathbb{R}$ with $\beta$ nowhere zero, and a controllable single-input linear system $\dot z = Az + vb$, such that the change of variables $z = T(x)$, $v = (u - \alpha(x))/\beta(x)$ carries the solutions of the system in $O$ onto the solutions of $\dot z = Az + vb$.

**Theorem.** The system is feedback linearizable about $x_0$ if and only if

1. the vectors $g(x_0), \mathrm{ad}_f g(x_0), \dots, \mathrm{ad}_f^{n-1} g(x_0)$ are linearly independent, and
2. the distribution $\Delta_{n-1}$ spanned by $g, \mathrm{ad}_f g, \dots, \mathrm{ad}_f^{n-2} g$ is involutive on some neighborhood of $x_0$: the bracket of any two of these fields lies pointwise in their span.

For $n = 1$ the condition is $g(x_0) \ne 0$. Both conditions are unchanged if the bracket is defined with the opposite sign.

## Depends on

- [Iterated Lie brackets of a family of vector fields](iterated-lie-brackets.md)

## Proof depends on

- [Vanishing iterated Lie derivatives](vanishing-iterated-lie-derivatives.md)
- [Nonvanishing mixed Lie derivatives](nonvanishing-mixed-lie-derivatives.md)
- [Independence from mixed Lie derivatives](independence-from-mixed-lie-derivatives.md)
- [Lie-derivative characterization of controller coordinates](lie-derivative-characterization-of-controller-coordinates.md)
- [Local first integrals of an involutive distribution](../../../Geometry/differential-geometry/differentiable-manifolds/differential-topology/submersions/local-first-integrals.md)
- [Inverse function theorem](../../calculus-in-normed-spaces/inverse-function-theorem.md)

## Expansion

- Define $L_h\psi(x)=D\psi(x)h(x)$ for a smooth scalar function $\psi$ and a smooth vector field $h$ on an open subset of $\mathbb{R}^n$, with $L_f^i$ denoting $i$ successive applications of $L_f$ and $L_f^0\psi=\psi$ (Sontag, 1998, Section 4.1, p. 142).
- Define the controller pair $(A_n,b_n)$ for each positive integer $n$ by $(A_n)_{r,r+1}=1$ for $1\leq r<n$, all other entries of $A_n$ zero, and $b_n=(0,\ldots,0,1)^{\mathsf T}$ (Sontag, 1998, Section 5.3, Equation (5.3), p. 199).
- Define feedback equivalence of two single-input systems on open sets $O$ and $\widetilde O$ by the existence of a diffeomorphism $T:O\to\widetilde O$ and smooth $\alpha,\beta:O\to\mathbb{R}$ with $\beta$ nowhere zero satisfying $DT(x)(f(x)+\alpha(x)g(x))=\widetilde f(T(x))$ and $\beta(x)DT(x)g(x)=\widetilde g(T(x))$ for every $x\in O$, where $(f,g)$ and $(\widetilde f,\widetilde g)$ are the respective system vector fields (Sontag, 1998, Section 5.3, Definition 5.3.1, p. 197).
- Prove that feedback equivalence on open state-space subsets is an equivalence relation (used without proof in Sontag, 1998, Section 5.3, proof of Lemma 5.3.5, p. 200).
- Prove that for $A,\widetilde A\in\mathbb{R}^{n\times n}$ and $b,\widetilde b\in\mathbb{R}^n$, if $T\in\mathrm{GL}(n)$, $F\in\mathbb{R}^{1\times n}$ and $V\in\mathbb{R}\setminus\{0\}$ satisfy $T^{-1}(A+bF)T=\widetilde A$ and $T^{-1}bV=\widetilde b$, then $\dot x=Ax+ub$ on any open $O\subseteq\mathbb{R}^n$ is feedback equivalent to $\dot x=\widetilde Ax+u\widetilde b$ on $T^{-1}O$ (used without proof in Sontag, 1998, Section 5.3, proof of Lemma 5.3.5, p. 200).
- Prove that every controllable single-input pair $(A,b)$ of dimension $n$ is linearly feedback equivalent to $(A_n,b_n)$ (Sontag, 1998, Section 5.2, Theorem 14, p. 191).
- Prove that the system $\Sigma:\dot x=f(x)+u\,g(x)$ is feedback linearizable about $x_0$ if and only if there are open sets $O\subseteq X$ and $W\subseteq\mathbb{R}^n$ with $x_0\in O$ such that $(\Sigma,O)$ is feedback equivalent to the controller system $\dot z=A_nz+vb_n$ on $W$ (Sontag, 1998, Section 5.3, Lemma 5.3.5, p. 200).
- Prove that a diffeomorphism $T$ carries the bracket of two smooth vector fields to the bracket of their images under $DT$ (not covered in Sontag, 1998, Section 5.3, proof of Theorem 15, pp. 203–204).
- Prove that replacing $f,g$ by $f+\alpha g,\beta g$, respectively, for smooth $\alpha,\beta$ with $\beta$ nowhere zero preserves the pointwise spans of the first $k$ iterated brackets for every positive integer $k$ (not covered in Sontag, 1998, Section 5.3, proof of Theorem 15, pp. 203–204).
- Prove that the controller fields $f(z)=A_nz$ and $g(z)=b_n$ satisfy $\mathrm{ad}_f^j g(z)=(-1)^jA_n^jb_n$ for every nonnegative integer $j$ (not covered in Sontag, 1998, Section 5.3, proof of Theorem 15, pp. 203–204).
- Prove that $b_n,A_nb_n,\ldots,A_n^{n-1}b_n$ are linearly independent (not covered in Sontag, 1998, Section 5.3, proof of Theorem 15, pp. 203–204).
- Prove that a distribution spanned by constant vector fields is involutive (not covered in Sontag, 1998, Section 5.3, proof of Theorem 15, pp. 203–204).
- Prove that linear independence of $g(x_0),\mathrm{ad}_f g(x_0),\ldots,\mathrm{ad}_f^{n-1}g(x_0)$ persists on a neighborhood of $x_0$ (Sontag, 1998, Section 5.3, proof of Theorem 15, p. 204).
- Prove that on an open set where $g,\mathrm{ad}_f g,\ldots,\mathrm{ad}_f^{n-1}g$ are pointwise linearly independent, any smooth $\varphi$ with nonzero gradient annihilating $g,\mathrm{ad}_f g,\ldots,\mathrm{ad}_f^{n-2}g$ has $\nabla\varphi\cdot\mathrm{ad}_f^{n-1}g\ne0$ everywhere (Sontag, 1998, Section 5.3, proof of Theorem 15, p. 204).
- Prove that if a smooth scalar function with nonzero gradient on an open set annihilates every vector of a constant-rank $(n-1)$ distribution there, then the distribution is involutive there (used without proof in Sontag, 1998, Section 5.3, proof of Theorem 15, necessity, p. 203).

## Background

- [Iterated Lie brackets of a family of vector fields](iterated-lie-brackets.md): brackets of vector fields

## Sources

- E. D. Sontag, *Mathematical Control Theory: Deterministic Finite Dimensional Systems*, 2nd ed., Texts in Applied Mathematics 6, Springer, 1998, <http://www.sontaglab.org/FTPDIR/sontag_mathematical_control_theory_springer98.pdf>, Section 5.3: feedback equivalence and Definition 5.3.2 (feedback linearizable about $x_0$, p. 199), Lemma 5.3.5 (equivalence to the controller form $(A_n, b_n)$) and Theorem 15 (feedback linearizable if and only if $g(x_0), \mathrm{ad}_f g(x_0), \dots, \mathrm{ad}_f^{n-1} g(x_0)$ are linearly independent and $\Delta_{n-1}$ is involutive near $x_0$, p. 200), with the proof by Frobenius' theorem.
