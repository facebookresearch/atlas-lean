# Positive semi-definiteness of the generic string kernel

**Definitions.** Let $\Sigma$ be the amino-acid alphabet and $\psi : \Sigma \to \mathbb R^d$ an encoding of residues by physico-chemical descriptors; for $y = (y_1,\dots,y_l) \in \Sigma^l$ let $\psi_l(y) \in \mathbb R^{ld}$ be the concatenation of $\psi(y_1),\dots,\psi(y_l)$. For strings $x, x'$, an integer $L \ge 1$ and $\sigma_p, \sigma_c > 0$, the generic string (GS) kernel is

$$\mathrm{GS}(x,x',L,\sigma_p,\sigma_c) = \sum_{l=1}^{L}\ \sum_{i=0}^{|x|-l}\ \sum_{j=0}^{|x'|-l} e^{-\frac{(i-j)^2}{2\sigma_p^2}}\, e^{-\frac{\|\psi_l(x_{i+1..i+l}) - \psi_l(x'_{j+1..j+l})\|^2}{2\sigma_c^2}}.$$

**Theorem.** For each $l \in \{1,\dots,L\}$ let $K_l : \Sigma^l \times \Sigma^l \to \mathbb R$ be a symmetric positive semi-definite kernel, and let $A, B : \mathbb R \to \mathbb R$ be such that, for all real $z, z'$, the function $t \mapsto B(z - t)\,B(z' - t)$ is Lebesgue integrable and $A(z - z') = \int_{-\infty}^{\infty} B(z - t)\,B(z' - t)\,dt$ ($A$ is a self-convolution of $B$). Then

$$K(x,x') = \sum_{l=1}^{L}\ \sum_{i=0}^{|x|-l}\ \sum_{j=0}^{|x'|-l} A(i - j)\, K_l\big((x_{i+1},\dots,x_{i+l}),(x'_{j+1},\dots,x'_{j+l})\big)$$

is symmetric positive semi-definite on strings of length at least $L$.

**Corollary.** The GS kernel is symmetric positive semi-definite for all $(L,\sigma_p,\sigma_c)$, so there is a feature map $\phi$ with $\mathrm{GS}(x,x') = \phi(x)\cdot\phi(x')$; in particular the kernel ridge regression solution $\alpha = (K + I/C)^{-1} e$ exists and is unique for every $C > 0$.

**Computation.** With $E(a,a') = \|\psi(a) - \psi(a')\|^2$ precomputed for all residue pairs, $\|\psi_l(y) - \psi_l(y')\|^2 = \sum_{k=1}^l E(y_k,y'_k)$, and

$$\mathrm{GS}(x,x',L,\sigma_p,\sigma_c) = \sum_{i=0}^{|x|}\sum_{j=0}^{|x'|} e^{-\frac{(i-j)^2}{2\sigma_p^2}}\, S_{i,j},\qquad S_{i,j} = \sum_{l=1}^{\min(L,|x|-i,|x'|-j)} e^{-\frac{1}{2\sigma_c^2}\sum_{k=1}^{l} E(x_{i+k},x'_{j+k})},$$

where the inner sums of $S_{i,j}$ share prefixes and are accumulated incrementally in $l$.

## Remarks

Giguère et al. (Theorem 1) state the theorem for any $A$ that is a convolution of a function $B$ by itself, $A(z - z') = \int_{-\infty}^{\infty} B(z - t)\,B(z' - t)\,dt$ for all real $z, z'$, and state no condition on $B$. That equation presupposes that these integrals exist, which is the integrability hypothesis of the statement. For a measurable $B$, the hypothesis amounts to the square-integrability of $B$, by the case $z = z'$ and the Cauchy–Schwarz inequality (derived). The hypothesis cannot be dropped if the integral of a function that is not Lebesgue integrable is read as $0$ (derived): $B(t) = |t|^{-1/2} e^{-t^2}$ gives $A(0) = 0 < A(1) = A(-1)$, and with $L = 1$ and $K_1(a, b) = 1$ if $a = b$ and $0$ otherwise, the strings $pq$ and $qp$ ($p \ne q$) have the kernel matrix with diagonal entries $0$ and off-diagonal entries $2A(1) > 0$, which is not positive semi-definite.

The hypothesis is implicit in the displayed equation of the source's Theorem 1, in its section "Symmetric positive semi-definiteness of the GS kernel", whose proof the source gives in its Additional file 1.

## Depends on

- [Positive-definite kernel](../../../../Analysis/hilbert-spaces/positive-definite-kernels/is-pos-def-kernel.md)

## Proof depends on

- [Inner products of features form a positive-definite kernel](../../../../Analysis/hilbert-spaces/positive-definite-kernels/is-pos-def-kernel-of-eq-inner.md)
- [Regularized kernel matrices are invertible](../../../../ComputerScience/machine-learning/supervised-learning/gaussian-process-regression/is-unit-det-kernel-matrix-add.md)

## Expansion

The kernel is symmetric, as $A(z - z') = A(z' - z)$ by the hypothesis and each $K_l$ is symmetric. For strings $x^{(1)}, \dots, x^{(m)}$ of length at least $L$ and reals $c_1, \dots, c_m$, the integrability of each $t \mapsto B(i - t)\,B(j - t)$ lets the finite sums pass under the integral:

$$\sum_{a,b} c_a c_b\, K(x^{(a)}, x^{(b)}) = \sum_{l=1}^{L} \int_{-\infty}^{\infty} \sum_{a,i}\ \sum_{b,j} c_a B(i - t)\; c_b B(j - t)\; K_l\big(x^{(a)}_{i+1..i+l}, x^{(b)}_{j+1..j+l}\big)\,dt,$$

and for every $t$ the integrand is nonnegative, since $K_l$ is positive semi-definite and the coefficients $c_a B(i - t)$ are real; so the sum is nonnegative. For the GS kernel, $K_l$ is a Gaussian RBF kernel on $\mathbb R^{ld}$, and the Gaussian shift penalty is a self-convolution because convolving two Gaussians gives a Gaussian:

$$e^{-\frac{(i-j)^2}{2\sigma_p^2}} = \frac{1}{\sigma_p}\sqrt{\frac{2}{\pi}} \int_{-\infty}^{\infty} e^{-\frac{(i-t)^2}{\sigma_p^2}}\, e^{-\frac{(j-t)^2}{\sigma_p^2}}\,dt.$$

Here $B$ is a multiple of $e^{-t^2/\sigma_p^2}$, so each $t \mapsto B(z - t)\,B(z' - t)$ is integrable.

Letting $\sigma_p \to 0$ forces aligned positions (weighted-degree type kernels), $\sigma_p \to \infty$ ignores positions (spectrum type kernels), and $\sigma_c \to 0$ turns residue similarity into exact matching.

## Sources

- S. Giguère, M. Marchand, F. Laviolette, A. Drouin, J. Corbeil, "Learning a peptide-protein binding affinity predictor with kernel ridge regression", BMC Bioinformatics 14:82 (2013), Eq (1), GS kernel definition, Theorem 1 and Eqs (5)–(11), <https://doi.org/10.1186/1471-2105-14-82>, PMCID PMC3651388.
