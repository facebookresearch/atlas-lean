# Positive semi-definiteness of the generic string kernel

**Definitions.** Let $\Sigma$ be an alphabet and $\psi : \Sigma \to \mathbb R^d$ an encoding of its letters; for $y = (y_1,\dots,y_l) \in \Sigma^l$ let $\psi_l(y) \in \mathbb R^{ld}$ be the concatenation of $\psi(y_1),\dots,\psi(y_l)$. For strings $x, x'$ over $\Sigma$, an integer $L \ge 0$ and $\sigma_p, \sigma_c > 0$, the generic string (GS) kernel is

$$\mathrm{GS}(x,x',L,\sigma_p,\sigma_c) = \sum_{l=1}^{L}\ \sum_{i=0}^{|x|-l}\ \sum_{j=0}^{|x'|-l} e^{-\frac{(i-j)^2}{2\sigma_p^2}}\, e^{-\frac{\|\psi_l(x_{i+1..i+l}) - \psi_l(x'_{j+1..j+l})\|^2}{2\sigma_c^2}}.$$

**Theorem.** For each $l \in \{1,\dots,L\}$ let $K_l : \Sigma^l \times \Sigma^l \to \mathbb R$ be a symmetric positive semi-definite kernel, and let $A, B : \mathbb R \to \mathbb R$ be such that, for all real $z, z'$, the function $t \mapsto B(z - t)\,B(z' - t)$ is Lebesgue integrable and $A(z - z') = \int_{-\infty}^{\infty} B(z - t)\,B(z' - t)\,dt$ ($A$ is a self-convolution of $B$). Then

$$K(x,x') = \sum_{l=1}^{L}\ \sum_{i=0}^{|x|-l}\ \sum_{j=0}^{|x'|-l} A(i - j)\, K_l\big((x_{i+1},\dots,x_{i+l}),(x'_{j+1},\dots,x'_{j+l})\big)$$

is symmetric positive semi-definite on strings of length at least $L$.

**Corollary.** For all $L \ge 0$ and $\sigma_p, \sigma_c > 0$:

- the GS kernel is symmetric positive semi-definite on all strings over $\Sigma$;
- there are a real Hilbert space $H$ and a map $\phi$ from the strings over $\Sigma$ to $H$ with $\mathrm{GS}(x, x') = \langle \phi(x), \phi(x') \rangle$ for all strings $x, x'$;
- for strings $x_1, \dots, x_m$, targets $e \in \mathbb R^m$ and $C > 0$, with $K$ the kernel matrix, $K + I/C$ is invertible, and $\alpha = (K + I/C)^{-1} e$ is the unique solution of $(K + I/C)\,\alpha = e$.

**Computation.** With $E(a,a') = \|\psi(a) - \psi(a')\|^2$ precomputed for all pairs of letters, $\|\psi_l(y) - \psi_l(y')\|^2 = \sum_{k=1}^l E(y_k,y'_k)$ for all words $y, y'$ of length $l$, and

$$\mathrm{GS}(x,x',L,\sigma_p,\sigma_c) = \sum_{i=0}^{|x|}\sum_{j=0}^{|x'|} e^{-\frac{(i-j)^2}{2\sigma_p^2}}\, S_{i,j},\qquad S_{i,j} = \sum_{l=1}^{\min(L,|x|-i,|x'|-j)} e^{-\frac{1}{2\sigma_c^2}\sum_{k=1}^{l} E(x_{i+k},x'_{j+k})}.$$

Computing each $S_{i,j}$ incrementally in $l$, multiplying a running product $t$, started at $1$, by $e^{-E(x_{i+l}, x'_{j+l})/(2\sigma_c^2)}$ and adding $t$ to $S_{i,j}$, takes one step for each of its $\min(L, |x|-i, |x'|-j)$ terms; so the evaluation of $\mathrm{GS}(x, x')$ by these sums takes $\sum_{i=0}^{|x|}\sum_{j=0}^{|x'|}\min(L,|x|-i,|x'|-j) \le L\,|x|\,|x'|$ steps.

## Remarks

Giguère et al. (Theorem 1) state the theorem for any $A$ that is a convolution of a function $B$ by itself, $A(z - z') = \int_{-\infty}^{\infty} B(z - t)\,B(z' - t)\,dt$ for all real $z, z'$, and state no condition on $B$. That equation presupposes that these integrals exist, which is the integrability hypothesis of the statement. For a measurable $B$, the hypothesis amounts to the square-integrability of $B$, by the case $z = z'$ and the Cauchy–Schwarz inequality (derived).

The hypothesis is implicit in the displayed equation of the source's Theorem 1, in its section "Symmetric positive semi-definiteness of the GS kernel", whose proof the source gives in its Additional file 1.

In the source the alphabet is that of the amino acids, with Theorem 1 for any alphabet, $L \ge 1$, and the GS kernel defined on strings of length at least $L$; for $L = 0$ every sum is empty.

The source counts the steps above as $O(L)$ operations for each $B_{i,j}$ (the $S_{i,j}$ above) and $O(|x||x'|L)$ for each evaluation (Eqs. (10)–(11)), leaving out the precomputation of $E$; each step is one step of the recurrence (10), one per term of (11).

## Expansion

The kernel is symmetric, as $A(z - z') = A(z' - z)$ by the hypothesis and each $K_l$ is symmetric. For strings $x^{(1)}, \dots, x^{(m)}$ of length at least $L$ and reals $c_1, \dots, c_m$, the integrability of each $t \mapsto B(i - t)\,B(j - t)$ lets the finite sums pass under the integral:

$$\sum_{a,b} c_a c_b\, K(x^{(a)}, x^{(b)}) = \sum_{l=1}^{L} \int_{-\infty}^{\infty} \sum_{a,i}\ \sum_{b,j} c_a B(i - t)\; c_b B(j - t)\; K_l\big(x^{(a)}_{i+1..i+l}, x^{(b)}_{j+1..j+l}\big)\,dt,$$

and for every $t$ the integrand is nonnegative, since $K_l$ is positive semi-definite and the coefficients $c_a B(i - t)$ are real; so the sum is nonnegative. For the GS kernel, $K_l$ is a Gaussian RBF kernel on $\mathbb R^{ld}$, and the Gaussian shift penalty is a self-convolution because convolving two Gaussians gives a Gaussian:

$$e^{-\frac{(i-j)^2}{2\sigma_p^2}} = \frac{1}{\sigma_p}\sqrt{\frac{2}{\pi}} \int_{-\infty}^{\infty} e^{-\frac{(i-t)^2}{\sigma_p^2}}\, e^{-\frac{(j-t)^2}{\sigma_p^2}}\,dt.$$

Here $B$ is a multiple of $e^{-t^2/\sigma_p^2}$, so each $t \mapsto B(z - t)\,B(z' - t)$ is integrable.

Letting $\sigma_p \to 0$ forces aligned positions (weighted-degree type kernels), $\sigma_p \to \infty$ ignores positions (spectrum type kernels), and $\sigma_c \to 0$ turns residue similarity into exact matching.

## Sources

- S. Giguère, M. Marchand, F. Laviolette, A. Drouin, J. Corbeil, "Learning a peptide-protein binding affinity predictor with kernel ridge regression", BMC Bioinformatics 14:82 (2013), Eq (1) and the remark after it (the inverse of $K + I/C$), the GS kernel definition, Eq (4), the paragraph before the subsection of Theorem 1 (the feature map), Theorem 1 and Eqs (5)–(11), <https://doi.org/10.1186/1471-2105-14-82>, PMCID PMC3651388.
