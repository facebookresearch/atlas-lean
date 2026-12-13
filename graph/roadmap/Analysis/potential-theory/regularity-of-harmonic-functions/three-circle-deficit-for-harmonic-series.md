# A sharp three-circle deficit bound for approximation by one harmonic degree

Let $u$ be a nonzero real harmonic function on the open disk $|z|<R$. Write $M(s)=\int_0^{2\pi}|u(se^{i\theta})|^2\,d\theta/(2\pi)$ for its circular mean square. Take $h>0$ and $r>0$ with $re^h<R$. Define the three-circle deficit and the best relative squared error on the middle circle by

$$
 D=\frac{M(re^{-h})M(re^h)}{M(r)^2}-1,\qquad
 \eta=\frac{1}{M(r)}\min_{H}\int_0^{2\pi}|u(re^{i\theta})-H(re^{i\theta})|^2\,\frac{d\theta}{2\pi},
$$

where $H$ ranges over real homogeneous harmonic polynomials of any single nonnegative degree, including constants. Then

$$
 0\le\eta\le\frac{D}{\cosh(2h)-1}.
$$

The deficit is zero exactly when $u$ itself is homogeneous of one degree. For $D>0$, equality in the upper bound holds exactly when $u$ has just two nonzero homogeneous components, their degrees are consecutive, and their mean squares on $|z|=r$ are equal. In particular the constant is sharp for every admissible choice of $r,h$.

## Depends on

- [Is Harmonic On](../../not-yet-classified/amr22-problem3027/is-harmonic-on.md): harmonicity means that the Euclidean Laplacian vanishes. Homogeneity is with respect to the disk center, and all circle norms here use normalized angular measure.

## Proof depends on

- [Harmonic functions are smooth](harmonic-functions-are-smooth.md): write $c_k(s)=\int u(se^{i\theta})e^{-ik\theta}\,d\theta/(2\pi)$. At $s>0$ one may differentiate under the circle integral. Applying the polar Laplace equation and twice integrating by parts in the periodic angle gives $s^2 c_k^{\prime\prime}+s c_k^\prime-k^2c_k=0$. In the variable $\log s$ this is a constant-coefficient equation. Boundedness near the center excludes the $s^{-|k|}$ solution for $k\ne0$ and the logarithmic solution for $k=0$. Thus $c_k(s)=A_ks^{|k|}$, with $A_{-k}=\overline{A_k}$. Grouping $\pm k$ gives for each $k\ge1$ a real homogeneous harmonic polynomial of degree $k$, a linear combination of $\operatorname{Re}z^k$ and $\operatorname{Im}z^k$. Conversely these span all homogeneous harmonic polynomials of that degree: in polar coordinates their angular factor solves $Y^{\prime\prime}+k^2Y=0$. Degree zero consists of the constants.
- [Parseval's identity on the circle](../../harmonic-analysis/fourier-series/convergence-of-fourier-series/parseval-identity-on-the-circle.md): let $a_0=|A_0|^2$ and $a_k=2|A_k|^2$ for $k>0$. Parseval gives $M(s)=\sum_{k\ge0}a_ks^{2k}$ for every $0<s<R$. Some $a_k$ is positive, since otherwise every continuous circle restriction vanishes in $L^2$ and hence everywhere. Put $p_k=a_kr^{2k}/M(r)$. These masses sum to one and attain their positive maximum $p_*$ since $p_k\to0$. Within each degree the orthogonal projection is exactly that degree’s component. Hence the minimum in the definition exists and $\eta=1-p_*$. Expanding the product of the two nonnegative convergent series at the extreme radii, pairing $(j,k)$ with $(k,j)$ and using $\sum_{j,k}p_jp_k=1$, yields $D=2\sum_{j<k}p_jp_k[\cosh(2h(k-j))-1]$. Thus $D=0$ exactly for a single occupied degree. Agreement in circle $L^2$ implies pointwise agreement by continuity, so this is a statement on the entire disk. For $j<k$ the bracket is at least $C=\cosh(2h)-1$, strictly greater if $k-j>1$. Therefore $D\ge C(1-\sum_kp_k^2)\ge C(1-p_*)$. In the first inequality equality requires every pair of occupied degrees to differ by one, and this condition suffices. For $D>0$ that leaves exactly two consecutive degrees. The second inequality has equality precisely when every positive $p_k$ equals $p_*$, because $p_*-\sum p_k^2=\sum p_k(p_*-p_k)$. Thus the two masses must both be $1/2$, and these conditions give equality back in the sum. The harmonic polynomial $u(z)=1+\sqrt2\operatorname{Re}z/r$ has exactly these masses at the prescribed middle radius and has $D>0$, proving sharpness.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=237), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §6.4.1, (6.4.10), printed p. 227, for the regular disk expansion in homogeneous sine and cosine modes. The quantitative three-circle deficit estimate, its optimal constant, and the equality characterization are deductions here, not assertions of (6.4.10).
