# Worked two-channel Comon kurtosis identifiability capstone

On a two-channel instantaneous mixture $X = A S$ of independent zero-mean unit-variance non-Gaussian sources with nonzero excess kurtosis, whitening yields $Z = Q S$ whose kurtosis objective $|\mathbb{E}[(w^{\mathsf{T}} Z)^4] - 3|$ attains its strict maxima solely at $\pm q_1, \pm q_2$, recovering $A$ up to signed column permutation.

**Theorem (Worked 2-channel Comon identifiability).** Let $A \in \mathrm{GL}(2, \mathbb{R})$ be an invertible $2 \times 2$ mixing matrix and let $S = (S_1, S_2)^{\mathsf{T}}$ have independent zero-mean unit-variance coordinates with finite fourth moments and nonzero excess kurtoses $\kappa_1 = \kappa_4(S_1) \ne 0$, $\kappa_2 = \kappa_4(S_2) \ne 0$. Let $V = \Sigma_X^{-1/2}$ be the symmetric whitening matrix for $\Sigma_X = A A^{\mathsf{T}}$, so $Z = V X = Q S$ with orthogonal $Q = [q_1, q_2] = V A \in O(2)$, and set

$$
J(w) = \bigl|\mathbb{E}\bigl[(w^{\mathsf{T}} Z)^4\bigr] - 3\bigr|, \qquad \|w\|_2 = 1.
$$

1. **Exact trigonometric formula:** Parameterizing $u = Q^{\mathsf{T}} w = (\cos\theta, \sin\theta)^{\mathsf{T}}$ yields

$$
J(w) = \bigl|\kappa_1 \cos^4\theta + \kappa_2 \sin^4\theta\bigr|.
$$

2. **Strict maxima and unique recovery:** The strict local maximizers of $J$ on the unit circle $\|w\|_2 = 1$ are **precisely** the four signed columns $\{\pm q_1, \pm q_2\}$, with values $J(\pm q_1) = |\kappa_1|$ and $J(\pm q_2) = |\kappa_2|$. In particular:
   - When both sources are $\operatorname{Uniform}(-\sqrt{3}, \sqrt{3})$ ($\kappa_1 = \kappa_2 = -6/5$), $J(w) = \frac{6}{5}(\cos^4\theta + \sin^4\theta) = \frac{6}{5}(1 - \frac{1}{2}\sin^2(2\theta))$ attains its strict **global** maximum $6/5$ solely at $\{\pm q_1, \pm q_2\}$ (and minimum $3/5$ at $\theta \equiv \pi/4 \pmod{\pi/2}$).
   - When both sources are $\operatorname{Laplace}(0, 1/\sqrt{2})$ ($\kappa_1 = \kappa_2 = 3$), $J(w) = 3(1 - \frac{1}{2}\sin^2(2\theta))$ attains its strict **global** maximum $3$ solely at $\{\pm q_1, \pm q_2\}$ (minimum $3/2$).
   - When $S_1 \sim \operatorname{Uniform}(-\sqrt{3}, \sqrt{3})$ ($\kappa_1 = -6/5$) and $S_2 \sim \operatorname{Laplace}(0, 1/\sqrt{2})$ ($\kappa_2 = 3$), $J(w)$ attains its strict global maximum $3$ at $\pm q_2$ and its only other strict local maximum $6/5$ at $\pm q_1$ (vanishing at $\tan^2\theta = \sqrt{2/5}$), uniquely determining $Q$ and hence $A = V^{-1} Q = \Sigma_X^{1/2} Q$ up to column permutation and sign.

**Remark (single Gaussian boundary case).** Relaxing the hypothesis $\kappa_2 \ne 0$ to allow one Gaussian source ($\kappa_2 = 0$, $\kappa_1 \ne 0$) yields $J(w) = |\kappa_1|\cos^4\theta$, which attains its strict global maximum solely at $\pm q_1$ (while $\pm q_2$ become global minima with $J(\pm q_2) = 0$); orthogonality in $\mathbb{R}^2$ then uniquely determines $\pm q_2$, matching Comon's at-most-one-Gaussian identifiability boundary.

**Worked synthetic matrix verification.** Take the concrete invertible mixing matrix

$$
A = \begin{pmatrix} 2 & -1 \\ 11/5 & 2/5 \end{pmatrix}, \qquad \det A = 3.
$$

Then $\Sigma_X = A A^{\mathsf{T}} = \begin{pmatrix} 5 & 4 \\ 4 & 5 \end{pmatrix}$ (eigenvalues $9$ and $1$), with exact symmetric positive-definite square root $\Sigma_X^{1/2} = \begin{pmatrix} 2 & 1 \\ 1 & 2 \end{pmatrix}$ and whitening matrix $V = \Sigma_X^{-1/2} = \frac{1}{3}\begin{pmatrix} 2 & -1 \\ -1 & 2 \end{pmatrix}$. Multiplying yields the Pythagorean orthogonal matrix

$$
Q = V A = \frac{1}{5}\begin{pmatrix} 3 & -4 \\ 4 & 3 \end{pmatrix} \in O(2), \qquad q_1 = \frac{1}{5}\begin{pmatrix} 3 \\ 4 \end{pmatrix}, \quad q_2 = \frac{1}{5}\begin{pmatrix} -4 \\ 3 \end{pmatrix}.
$$

The strict local maximizers of $J$ on $S^1$ are $\pm(3/5, 4/5)^{\mathsf{T}}$ and $\pm(-4/5, 3/5)^{\mathsf{T}}$, and forming $\Sigma_X^{1/2}[\pm q_1, \pm q_2]$ reconstructs $A$ exactly up to column permutation and sign.

**Proof sketch.** Setting $g(\theta) = \kappa_1\cos^4\theta + \kappa_2\sin^4\theta$ gives $g'(\theta) = -4\cos\theta\sin\theta(\kappa_1\cos^2\theta - \kappa_2\sin^2\theta)$ with $g''(0) = -4\kappa_1$ and $g''(\pi/2) = -4\kappa_2$. Thus $\theta \in \{0, \pi\}$ and $\theta \in \{\pi/2, 3\pi/2\}$ are always strict local maximizers of $|g|$. Interior critical points of $g$ exist only when $\kappa_1\kappa_2 > 0$, at $\tan^2\theta^* = \kappa_1 / \kappa_2$, where $|g(\theta^*)| = |\kappa_1\kappa_2|/(|\kappa_1| + |\kappa_2|) < \min(|\kappa_1|, |\kappa_2|)$ is a strict local minimum; when $\kappa_1\kappa_2 < 0$, the only other non-smooth critical points of $|g|$ are its zeros, which are global minima.

## Depends on

- [Whitening and orthogonal reduction of linear ICA](whitening-and-orthogonal-reduction.md)
- [Additivity and quartic homogeneity of the fourth-order cumulant](kurtosis-additivity-and-homogeneity.md)

## Proof depends on

- [Whitening and orthogonal reduction of linear ICA](whitening-and-orthogonal-reduction.md)
- [Additivity and quartic homogeneity of the fourth-order cumulant](kurtosis-additivity-and-homogeneity.md)
- [Spherical local maxima of the absolute kurtosis contrast](kurtosis-contrast-local-extrema-theorem.md)

## Sources

- P. Comon, "Independent component analysis, A new concept?", *Signal Processing* 36(3) (1994), 287–314, Sections 2 and 3.2, [doi:10.1016/0165-1684(94)90029-9](https://doi.org/10.1016/0165-1684(94)90029-9).
- A. Hyvärinen, J. Karhunen and E. Oja, *Independent Component Analysis*, Wiley, 2001, Sections 7.4 and 8.2, [doi:10.1002/0471221317](https://doi.org/10.1002/0471221317).
